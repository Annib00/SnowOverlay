using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Runtime.InteropServices;
using System.Text;
using System.Windows;
using System.Windows.Controls;
using System.Windows.Input;
using System.Windows.Interop;
using System.Windows.Media;
using System.Windows.Media.Imaging;
using System.Windows.Shapes;
using System.Windows.Threading;

namespace ChristmasSnowOverlay
{
    public partial class MainWindow : Window
    {
        // Δομή RECT όπως την περιμένει το Win32 GetWindowRect
        [StructLayout(LayoutKind.Sequential)]
        private struct RECT
        {
            public int Left, Top, Right, Bottom;
        }

        private const int GWL_EXSTYLE = -20;
        private const int WS_EX_TOOLWINDOW = 0x00000080;
        private const int DWMWA_CLOAKED = 14;
        private const uint GA_ROOT = 2;

        private delegate bool EnumWindowsProc(IntPtr hWnd, IntPtr lParam);

        [DllImport("user32.dll", CharSet = CharSet.Unicode)]
        private static extern IntPtr FindWindow(string lpClassName, string? lpWindowName);

        [DllImport("user32.dll")]
        private static extern bool EnumWindows(EnumWindowsProc lpEnumFunc, IntPtr lParam);

        [DllImport("user32.dll")]
        [return: MarshalAs(UnmanagedType.Bool)]
        private static extern bool IsWindowVisible(IntPtr hWnd);

        [DllImport("user32.dll")]
        [return: MarshalAs(UnmanagedType.Bool)]
        private static extern bool IsIconic(IntPtr hWnd);

        [DllImport("user32.dll")]
        [return: MarshalAs(UnmanagedType.Bool)]
        private static extern bool IsZoomed(IntPtr hWnd);

        [DllImport("user32.dll")]
        [return: MarshalAs(UnmanagedType.Bool)]
        private static extern bool GetWindowRect(IntPtr hWnd, out RECT lpRect);

        [DllImport("user32.dll", SetLastError = true)]
        private static extern int GetWindowLong(IntPtr hWnd, int nIndex);

        [DllImport("user32.dll", CharSet = CharSet.Unicode)]
        private static extern int GetWindowText(IntPtr hWnd, StringBuilder lpString, int nMaxCount);

        [DllImport("user32.dll", CharSet = CharSet.Unicode)]
        private static extern int GetClassName(IntPtr hWnd, StringBuilder lpClassName, int nMaxCount);

        [DllImport("user32.dll")]
        private static extern IntPtr GetAncestor(IntPtr hwnd, uint gaFlags);

        [DllImport("user32.dll")]
        private static extern uint GetWindowThreadProcessId(IntPtr hWnd, out uint lpdwProcessId);

        [DllImport("dwmapi.dll")]
        private static extern int DwmGetWindowAttribute(IntPtr hwnd, int dwAttribute, out int pvAttribute, int cbAttribute);

        // Μια νιφάδα χιονιού
        private struct Flake
        {
            public double X, Y, Speed, Size;
        }

        // Κομμάτι χιονιού που πέφτει όταν κλείνει παράθυρο ή πετιέται από το εκχιονιστικό
        private struct FallingChunk
        {
            public double X;
            public double Y;
            public double Vy;
            public double Vx;
            public double Amount;
            public bool ExactToFloor;
        }

        // Τοποθετημένη χιονόμπαλα (κρατάει και αν ήταν πάνω σε παράθυρο για να πέσει αν κλείσει)
        private struct PlacedBall
        {
            public double X, Y, Radius;
            public bool OnWindow;
        }

        // Χιονάνθρωπος από ακριβώς 3 στοιβαγμένες χιονόμπαλες
        private struct Snowman
        {
            public double CenterX;
            public double BaseY;
            public double Scale;
            public double SnowAmount;
            public bool OnWindow;
        }

        private readonly Random _rng = new Random();
        private readonly List<Flake> _flakes = new List<Flake>();
        private readonly List<FallingChunk> _fallingChunks = new List<FallingChunk>();
        private readonly List<PlacedBall> _placedBalls = new List<PlacedBall>();
        private readonly List<Snowman> _snowmen = new List<Snowman>();
        private readonly List<RECT> _visibleWindows = new List<RECT>();
        private readonly DispatcherTimer _timer = new DispatcherTimer(DispatcherPriority.Render);

        // Ύψος στρώματος χιονιού ανά στήλη x στο taskbar και στα παράθυρα
        private double[] _floorPile = Array.Empty<double>();
        private double[] _windowPile = Array.Empty<double>();
        // Ενεργή επιφάνεια (Y σε DIPs) σε κάθε στήλη x
        private double[] _surfaceY = Array.Empty<double>();
        // Προηγούμενη επιφάνεια Y για εντοπισμό κλεισίματος/κατεβάσματος παραθύρου
        private double[] _prevSurfaceY = Array.Empty<double>();

        private double _taskbarTop = 0;
        private bool _isFullscreenCovered = false;
        private bool _holdingBall = false;
        private double _ballRadius = 0;
        private bool _plowingSnow = false;
        private double _plowPrevX = 0;
        private bool _plowFacingLeft = false;
        private ImageSource? _plowImageSource;
        private Point _lastPointerPos = new Point(0, 0);
        private Point _smoothBallPos = new Point(0, 0);
        private Point _smoothPlowPos = new Point(0, 0);
        private double _dpiX = 1.0;
        private double _dpiY = 1.0;

        public MainWindow()
        {
            InitializeComponent();
            Loaded += OnLoaded;
            Closed += (s, e) => Mouse.OverrideCursor = null;

            // Esc για έξοδο, Space για γρήγορο γέμισμα χιονιού
            KeyDown += (s, e) =>
            {
                if (e.Key == Key.Escape)
                {
                    Mouse.OverrideCursor = null;
                    Close();
                }

                if (e.Key == Key.Space && _floorPile.Length > 0)
                {
                    for (int x = 0; x < _floorPile.Length; x++)
                    {
                        _floorPile[x] = Math.Min(45, _floorPile[x] + 15);
                        if (_surfaceY[x] < _taskbarTop - 5)
                            _windowPile[x] = Math.Min(45, _windowPile[x] + 15);
                    }
                }
            };

            // Συνεχής ενημέρωση θέσης δείκτη και κατεύθυνσης εκχιονιστικού
            PreviewMouseMove += (s, e) =>
            {
                Point pos = e.GetPosition(this);
                UpdatePlowDirection(pos.X);
                _lastPointerPos = pos;
            };

            MouseMove += (s, e) =>
            {
                Point pos = e.GetPosition(this);
                UpdatePlowDirection(pos.X);
                _lastPointerPos = pos;
            };

            // Πατημένο αριστερό κλικ: ξεκινά χιονόμπαλα που μαζεύει χιόνι όσο ακουμπάει χιόνι
            MouseLeftButtonDown += (s, e) =>
            {
                if (_isFullscreenCovered) return;
                Point p = e.GetPosition(this);
                _lastPointerPos = p;
                _smoothBallPos = p;
                _holdingBall = true;
                _ballRadius = 6;
                CaptureMouse();
            };

            // Όταν αφήνεις το αριστερό κλικ: η χιονόμπαλα μένει εκεί που την άφησες
            MouseLeftButtonUp += (s, e) =>
            {
                if (IsMouseCaptured)
                    ReleaseMouseCapture();

                if (_holdingBall && _ballRadius > 3)
                {
                    Point cur = e.GetPosition(this);
                    if (cur.X == 0 && cur.Y == 0) cur = _lastPointerPos;

                    int col = Math.Max(0, Math.Min(_surfaceY.Length - 1, (int)cur.X));
                    bool onWin = _surfaceY.Length > 0 && _surfaceY[col] < _taskbarTop - 1;

                    _placedBalls.Add(new PlacedBall
                    {
                        X = cur.X,
                        Y = cur.Y,
                        Radius = _ballRadius,
                        OnWindow = onWin
                    });

                    TryBuildSnowmanFromStackedBalls();
                }

                _holdingBall = false;
                _ballRadius = 0;
            };

            // Πατημένο δεξί κλικ: εκχιονιστικό με εικόνα και αλλαγή δείκτη ποντικιού
            MouseRightButtonDown += (s, e) =>
            {
                if (_isFullscreenCovered) return;
                Point p = e.GetPosition(this);
                _lastPointerPos = p;
                _smoothPlowPos = p;
                _plowPrevX = p.X;
                _plowingSnow = true;
                Mouse.OverrideCursor = Cursors.None;
                CaptureMouse();
            };

            MouseRightButtonUp += (s, e) =>
            {
                if (IsMouseCaptured)
                    ReleaseMouseCapture();
                _plowingSnow = false;
                Mouse.OverrideCursor = null;
            };
        }

        // Ενημερώνει αν η εικόνα κοιτάει αριστερά ή δεξιά ανάλογα με την κίνηση στο X
        private void UpdatePlowDirection(double currentX)
        {
            double dx = currentX - _plowPrevX;
            if (dx < -1.5)
            {
                _plowFacingLeft = true;
                _plowPrevX = currentX;
            }
            else if (dx > 1.5)
            {
                _plowFacingLeft = false;
                _plowPrevX = currentX;
            }
        }

        // Αφαιρεί ουδέτερο λευκό/ανοιχτό φόντο κρατώντας πιο ζωντανά τα χρώματα του εκχιονιστικού
        private static BitmapSource RemoveWhiteBackground(BitmapSource source)
        {
            var converted = new FormatConvertedBitmap(source, PixelFormats.Pbgra32, null, 0);
            int width = converted.PixelWidth;
            int height = converted.PixelHeight;
            int stride = width * 4;
            byte[] pixels = new byte[height * stride];
            converted.CopyPixels(pixels, stride, 0);

            for (int i = 0; i < pixels.Length; i += 4)
            {
                byte b = pixels[i];
                byte g = pixels[i + 1];
                byte r = pixels[i + 2];

                int maxC = Math.Max(r, Math.Max(g, b));
                int minC = Math.Min(r, Math.Min(g, b));
                int saturation = maxC - minC;

                // Καθαρίζει το λευκό / πολύ ανοιχτό φόντο χωρίς έντονο χρώμα
                if (r >= 225 && g >= 225 && b >= 225 && saturation <= 22)
                {
                    pixels[i] = 0;
                    pixels[i + 1] = 0;
                    pixels[i + 2] = 0;
                    pixels[i + 3] = 0;
                }
                else if (r >= 205 && g >= 205 && b >= 205 && saturation <= 12)
                {
                    pixels[i + 3] = 70;
                }
            }

            var result = new WriteableBitmap(width, height, converted.DpiX, converted.DpiY, PixelFormats.Pbgra32, null);
            result.WritePixels(new Int32Rect(0, 0, width, height), pixels, stride, 0);
            result.Freeze();
            return result;
        }

        // Φορτώνει εικόνα εκχιονιστικού από Assets/snowplow.jpg και αφαιρεί το λευκό φόντο
        private ImageSource LoadPlowImage()
        {
            try
            {
                string assetsDir = System.IO.Path.Combine(AppDomain.CurrentDomain.BaseDirectory, "Assets");
                string jpgPath = System.IO.Path.Combine(assetsDir, "snowplow.jpg");
                string pngPath = System.IO.Path.Combine(assetsDir, "snowplow.png");
                string? imagePath = System.IO.File.Exists(jpgPath) ? jpgPath : (System.IO.File.Exists(pngPath) ? pngPath : null);

                if (imagePath != null)
                {
                    var bmp = new BitmapImage();
                    bmp.BeginInit();
                    bmp.UriSource = new Uri(imagePath, UriKind.Absolute);
                    bmp.CacheOption = BitmapCacheOption.OnLoad;
                    bmp.EndInit();
                    bmp.Freeze();
                    return RemoveWhiteBackground(bmp);
                }
            }
            catch
            {
            }

            // Πρόχειρο fallback αν δεν βρεθεί εικόνα στον φάκελο
            var wb = new WriteableBitmap(48, 24, 96, 96, PixelFormats.Pbgra32, null);
            int stride = wb.PixelWidth * 4;
            byte[] pixels = new byte[wb.PixelHeight * stride];

            for (int y = 0; y < wb.PixelHeight; y++)
            {
                for (int x = 0; x < wb.PixelWidth; x++)
                {
                    int idx = y * stride + x * 4;
                    bool isBody = x >= 8 && x <= 32 && y >= 6 && y <= 18;
                    bool isBlade = x >= 33 && x <= 42 && y >= 10 && y <= 20;

                    if (isBody)
                    {
                        pixels[idx + 0] = 20;
                        pixels[idx + 1] = 140;
                        pixels[idx + 2] = 255;
                        pixels[idx + 3] = 255;
                    }
                    else if (isBlade)
                    {
                        pixels[idx + 0] = 220;
                        pixels[idx + 1] = 220;
                        pixels[idx + 2] = 220;
                        pixels[idx + 3] = 255;
                    }
                }
            }

            wb.WritePixels(new Int32Rect(0, 0, wb.PixelWidth, wb.PixelHeight), pixels, stride, 0);
            wb.Freeze();
            return wb;
        }

        private Point GetCurrentPointerPosition()
        {
            try
            {
                Point p = Mouse.GetPosition(this);
                if (!double.IsNaN(p.X) && !double.IsNaN(p.Y))
                {
                    UpdatePlowDirection(p.X);
                    _lastPointerPos = p;
                    return p;
                }
            }
            catch
            {
            }
            return _lastPointerPos;
        }

        // Εκχιονιστικό: σπρώχνει/καθαρίζει το στρωμένο χιόνι και διαλύει χιονάνθρωπο ή απλή χιονόμπαλα πετώντας χιόνι
        private void PlowSnowAt(Point cur)
        {
            if (_floorPile.Length == 0 || _surfaceY.Length == 0) return;

            int pushDir = _plowFacingLeft ? -1 : 1;

            // Έλεγχος αν το εκχιονιστικό βρίσκει χιονάνθρωπο για να τον καταστρέψει με πέταγμα χιονιού
            for (int i = _snowmen.Count - 1; i >= 0; i--)
            {
                Snowman sm = _snowmen[i];
                double s = sm.Scale * 1.18;
                double approxHeight = 62.0 * s;
                double approxHalfWidth = 24.0 * s;

                bool hitX = Math.Abs(cur.X - sm.CenterX) <= approxHalfWidth + 24.0;
                bool hitY = cur.Y >= sm.BaseY - approxHeight - 16.0 && cur.Y <= sm.BaseY + 14.0;

                if (hitX && hitY)
                {
                    for (int k = 0; k < 14 && _fallingChunks.Count < 900; k++)
                    {
                        double sideSpread = (_rng.NextDouble() * 2.0 - 0.35) * pushDir;
                        double heightFrac = _rng.NextDouble();
                        double spawnY = Math.Max(0, sm.BaseY - approxHeight * heightFrac);

                        _fallingChunks.Add(new FallingChunk
                        {
                            X = Math.Max(0, Math.Min(_floorPile.Length - 1, sm.CenterX + (_rng.NextDouble() - 0.5) * 28.0)),
                            Y = spawnY,
                            Vy = -1.8 + _rng.NextDouble() * 4.2,
                            Vx = sideSpread * (2.6 + _rng.NextDouble() * 3.0),
                            Amount = 3.8,
                            ExactToFloor = false
                        });
                    }

                    _snowmen.RemoveAt(i);
                }
            }

            // Έλεγχος αν το εκχιονιστικό βρίσκει απλή τοποθετημένη χιονόμπαλα για να τη διαλύσει με πέταγμα χιονιού
            for (int i = _placedBalls.Count - 1; i >= 0; i--)
            {
                PlacedBall pb = _placedBalls[i];
                double dx = cur.X - pb.X;
                double dy = cur.Y - pb.Y;
                double hitRadius = pb.Radius + 24.0;

                if (dx * dx + dy * dy <= hitRadius * hitRadius)
                {
                    int chunkCount = Math.Max(8, Math.Min(16, (int)(pb.Radius * 0.55)));
                    for (int k = 0; k < chunkCount && _fallingChunks.Count < 900; k++)
                    {
                        double sideSpread = (_rng.NextDouble() * 2.0 - 0.35) * pushDir;
                        _fallingChunks.Add(new FallingChunk
                        {
                            X = Math.Max(0, Math.Min(_floorPile.Length - 1, pb.X + (_rng.NextDouble() - 0.5) * pb.Radius * 1.4)),
                            Y = Math.Max(0, pb.Y + (_rng.NextDouble() - 0.5) * pb.Radius * 1.2),
                            Vy = -1.8 + _rng.NextDouble() * 4.0,
                            Vx = sideSpread * (2.5 + _rng.NextDouble() * 2.8),
                            Amount = Math.Max(2.2, pb.Radius * 0.14),
                            ExactToFloor = false
                        });
                    }

                    _placedBalls.RemoveAt(i);
                }
            }

            int plowRadius = 28;
            int centerX = (int)cur.X;
            int minIdx = Math.Max(0, centerX - plowRadius);
            int maxIdx = Math.Min(_floorPile.Length - 1, centerX + plowRadius);
            double clearedSum = 0;

            for (int idx = minIdx; idx <= maxIdx; idx++)
            {
                bool hasWin = _surfaceY[idx] < _taskbarTop - 1;
                double[] targetArr = hasWin ? _windowPile : _floorPile;
                double pileAtIdx = targetArr[idx];
                if (pileAtIdx <= 0.1) continue;

                double snowTopY = _surfaceY[idx] - pileAtIdx;
                double snowBottomY = _surfaceY[idx];

                if (cur.Y >= snowTopY - 32 && cur.Y <= snowBottomY + 18)
                {
                    double removed = Math.Min(pileAtIdx, 5.5);
                    targetArr[idx] -= removed;
                    clearedSum += removed;

                    int nextIdx = idx + pushDir * 8;
                    if (nextIdx >= 0 && nextIdx < targetArr.Length)
                    {
                        bool nextHasWin = _surfaceY[nextIdx] < _taskbarTop - 1;
                        if (nextHasWin == hasWin)
                        {
                            targetArr[nextIdx] = Math.Min(45, targetArr[nextIdx] + removed * 0.25);
                        }
                    }
                }
            }

            if (clearedSum > 2.0 && _fallingChunks.Count < 900)
            {
                _fallingChunks.Add(new FallingChunk
                {
                    X = Math.Max(0, Math.Min(_floorPile.Length - 1, cur.X + pushDir * 10)),
                    Y = Math.Max(0, cur.Y - 6),
                    Vy = 3.5 + _rng.NextDouble() * 2.5,
                    Vx = pushDir * (2.2 + _rng.NextDouble() * 1.8),
                    Amount = Math.Min(6.0, clearedSum * 0.12),
                    ExactToFloor = false
                });
            }
        }

        // Φτιάχνει χιονάνθρωπο ΜΟΝΟ όταν υπάρχουν ακριβώς 3 στοιβαγμένες χιονόμπαλες (λίγο πιο μεγάλος σε μέγεθος)
        private void TryBuildSnowmanFromStackedBalls()
        {
            if (_placedBalls.Count < 3) return;

            for (int i = 0; i < _placedBalls.Count; i++)
            {
                var stack = new List<int> { i };

                for (int j = 0; j < _placedBalls.Count; j++)
                {
                    if (i == j) continue;
                    if (Math.Abs(_placedBalls[j].X - _placedBalls[i].X) <= 30)
                    {
                        stack.Add(j);
                    }
                }

                // Αυστηρά 3 μπάλες: ούτε λιγότερες ούτε περισσότερες
                if (stack.Count == 3)
                {
                    stack.Sort((a, b) => _placedBalls[b].Y.CompareTo(_placedBalls[a].Y));

                    var bottom = _placedBalls[stack[0]];
                    var middle = _placedBalls[stack[1]];
                    var top = _placedBalls[stack[2]];

                    double avgX = (bottom.X + middle.X + top.X) / 3.0;
                    double baseY = bottom.Y + bottom.Radius;
                    double scale = Math.Max(0.95, Math.Min(1.75, (bottom.Radius / 14.0) * 1.15));
                    int col = Math.Max(0, Math.Min(_surfaceY.Length - 1, (int)avgX));
                    bool onWindow = bottom.OnWindow || (_surfaceY.Length > 0 && _surfaceY[col] < _taskbarTop - 1);

                    double totalSnow = (bottom.Radius + middle.Radius + top.Radius) * 1.25;

                    _snowmen.Add(new Snowman
                    {
                        CenterX = avgX,
                        BaseY = baseY,
                        Scale = scale,
                        SnowAmount = totalSnow,
                        OnWindow = onWindow
                    });

                    var toRemove = new List<int> { stack[0], stack[1], stack[2] };
                    toRemove.Sort((a, b) => b.CompareTo(a));
                    foreach (int idx in toRemove)
                    {
                        _placedBalls.RemoveAt(idx);
                    }

                    break;
                }
            }
        }

        // Δημιουργεί διάσπαρτα κομμάτια πτώσης με επαρκή όγκο ώστε να παίρνει και ύψος και πλάτος κάτω
        private void SpawnFallingSnowFromWindowItem(int centerCol, int halfSpan, double startY, double totalAmount)
        {
            int wideSpan = halfSpan + 10;
            int startX = Math.Max(0, centerCol - wideSpan);
            int endX = Math.Min(_floorPile.Length - 1, centerCol + wideSpan);

            List<int> targetCols = new List<int>();
            for (int x = startX; x <= endX; x += 2)
            {
                targetCols.Add(x);
            }
            if (targetCols.Count == 0)
            {
                targetCols.Add(Math.Max(0, Math.Min(_floorPile.Length - 1, centerCol)));
            }

            double perChunk = (totalAmount * 1.45) / targetCols.Count;

            foreach (int x in targetCols)
            {
                if (_fallingChunks.Count >= 900) break;

                double jitterY = _rng.NextDouble() * 26.0 - 13.0;
                double vy = 6.2 + _rng.NextDouble() * 4.5;
                double vx = (_rng.NextDouble() - 0.5) * 1.6;

                _fallingChunks.Add(new FallingChunk
                {
                    X = x,
                    Y = Math.Max(0, startY + jitterY),
                    Vy = vy,
                    Vx = vx,
                    Amount = perChunk,
                    ExactToFloor = false
                });
            }
        }

        private void OnLoaded(object sender, RoutedEventArgs e)
        {
            _plowImageSource = LoadPlowImage();

            int width = ActualWidth > 0 ? (int)ActualWidth : (int)SystemParameters.PrimaryScreenWidth;
            if (width <= 0) width = 1280; // πρόχειρο fallback

            _floorPile = new double[width];
            _windowPile = new double[width];
            _surfaceY = new double[width];
            _prevSurfaceY = new double[width];

            for (int i = 0; i < 340; i++)
            {
                _flakes.Add(new Flake
                {
                    X = _rng.Next(0, width),
                    Y = _rng.Next(-600, 0),
                    Speed = 1.8 + _rng.NextDouble() * 1.1,
                    Size = _rng.Next(2, 4)
                });
            }

            _timer.Interval = TimeSpan.FromMilliseconds(16);
            _timer.Tick += OnTick;
            _timer.Start();
        }

        private double GetTaskbarTopDip(double screenHeight)
        {
            IntPtr tray = FindWindow("Shell_TrayWnd", null);
            if (tray != IntPtr.Zero && IsWindowVisible(tray) && GetWindowRect(tray, out RECT tr))
            {
                double topDip = tr.Top / _dpiY;
                if (topDip >= screenHeight * 0.6 && topDip <= screenHeight + 10)
                    return Math.Min(screenHeight - 1, topDip);
            }

            double workBottom = SystemParameters.WorkArea.Bottom;
            if (workBottom >= screenHeight * 0.6 && workBottom <= screenHeight + 10)
                return Math.Min(screenHeight - 1, workBottom);

            return Math.Max(0, screenHeight - 48);
        }

        private static double GetSmoothSpreadWeight(int dist, int radius)
        {
            if (radius <= 0) return 1.0;
            double t = Math.Min(1.0, Math.Abs(dist) / (double)(radius + 1));
            double falloff = 1.0 - (t * t);
            return 0.55 + 0.45 * falloff;
        }

        private static void SoftenPile(double[] pile, bool[]? mask = null)
        {
            if (pile.Length < 3) return;
            double[] copy = (double[])pile.Clone();
            for (int x = 1; x < pile.Length - 1; x++)
            {
                if (mask != null && !mask[x]) continue;
                double avg = (copy[x - 1] + copy[x] * 2.0 + copy[x + 1]) / 4.0;
                pile[x] = copy[x] * 0.72 + avg * 0.28;
            }
        }

        private void AddExactFloorAmount(int centerX, double amount, int radius)
        {
            if (_floorPile.Length == 0 || amount <= 0) return;

            double totalWeight = 0;
            int minIdx = Math.Max(0, centerX - radius);
            int maxIdx = Math.Min(_floorPile.Length - 1, centerX + radius);

            for (int idx = minIdx; idx <= maxIdx; idx++)
            {
                totalWeight += GetSmoothSpreadWeight(idx - centerX, radius);
            }

            if (totalWeight <= 0) return;

            for (int idx = minIdx; idx <= maxIdx; idx++)
            {
                double w = GetSmoothSpreadWeight(idx - centerX, radius) / totalWeight;
                _floorPile[idx] = Math.Min(45, _floorPile[idx] + amount * w);
            }

            SoftenPile(_floorPile);
        }

        private void AddPileToTarget(double[] targetPile, int centerX, double amount, int radius, bool[]? allowedMask = null)
        {
            if (targetPile.Length == 0 || amount <= 0) return;

            double totalWeight = 0;
            int minIdx = Math.Max(0, centerX - radius);
            int maxIdx = Math.Min(targetPile.Length - 1, centerX + radius);

            for (int idx = minIdx; idx <= maxIdx; idx++)
            {
                if (allowedMask != null && !allowedMask[idx]) continue;
                totalWeight += GetSmoothSpreadWeight(idx - centerX, radius);
            }

            if (totalWeight <= 0) return;

            for (int idx = minIdx; idx <= maxIdx; idx++)
            {
                if (allowedMask != null && !allowedMask[idx]) continue;
                double w = GetSmoothSpreadWeight(idx - centerX, radius) / totalWeight;
                targetPile[idx] = Math.Min(45, targetPile[idx] + amount * w);
            }

            SoftenPile(targetPile, allowedMask);
        }

        private void AddFloorSpread(int centerX, double amount, int radius)
        {
            if (_floorPile.Length == 0 || amount <= 0) return;
            for (int d = -radius; d <= radius; d++)
            {
                int idx = centerX + d;
                if (idx >= 0 && idx < _floorPile.Length)
                {
                    double w = GetSmoothSpreadWeight(d, radius);
                    _floorPile[idx] = Math.Min(45, _floorPile[idx] + amount * w);
                }
            }
            SoftenPile(_floorPile);
        }

        private void AddWindowSpread(int centerX, double amount, int radius)
        {
            if (_windowPile.Length == 0 || amount <= 0) return;
            bool[] hasWinMask = new bool[_windowPile.Length];
            for (int d = -radius; d <= radius; d++)
            {
                int idx = centerX + d;
                if (idx >= 0 && idx < _windowPile.Length && _surfaceY[idx] < _taskbarTop - 1)
                {
                    double w = GetSmoothSpreadWeight(d, radius);
                    _windowPile[idx] = Math.Min(45, _windowPile[idx] + amount * w);
                    hasWinMask[idx] = true;
                }
            }
            SoftenPile(_windowPile, hasWinMask);
        }

        private bool IsVisualStudioOrDevWindow(IntPtr hWnd)
        {
            IntPtr root = GetAncestor(hWnd, GA_ROOT);
            if (root == IntPtr.Zero) root = hWnd;

            StringBuilder title = new StringBuilder(256);
            GetWindowText(root, title, title.Capacity);
            string titleStr = title.ToString();

            StringBuilder cls = new StringBuilder(256);
            GetClassName(root, cls, cls.Capacity);
            string clsStr = cls.ToString();

            if (titleStr.Contains("Visual Studio", StringComparison.OrdinalIgnoreCase) ||
                titleStr.Contains("XAML Live Preview", StringComparison.OrdinalIgnoreCase) ||
                clsStr.Contains("VisualStudio", StringComparison.OrdinalIgnoreCase) ||
                clsStr.Contains("Microsoft Visual Studio", StringComparison.OrdinalIgnoreCase))
            {
                return true;
            }

            try
            {
                GetWindowThreadProcessId(root, out uint pid);
                if (pid != 0)
                {
                    using var proc = Process.GetProcessById((int)pid);
                    string procName = proc.ProcessName;
                    if (procName.Equals("devenv", StringComparison.OrdinalIgnoreCase) ||
                        procName.Contains("VisualStudio", StringComparison.OrdinalIgnoreCase) ||
                        procName.Contains("DesignTools", StringComparison.OrdinalIgnoreCase) ||
                        procName.Contains("WpfTap", StringComparison.OrdinalIgnoreCase))
                    {
                        return true;
                    }
                }
            }
            catch
            {
            }

            return false;
        }

        private void UpdateSurfaces(double screenWidth, double screenHeight)
        {
            if (_surfaceY.Length == 0) return;

            var source = PresentationSource.FromVisual(this);
            _dpiX = source?.CompositionTarget?.TransformToDevice.M11 ?? 1.0;
            _dpiY = source?.CompositionTarget?.TransformToDevice.M22 ?? 1.0;
            if (_dpiX <= 0) _dpiX = 1.0;
            if (_dpiY <= 0) _dpiY = 1.0;

            IntPtr myHwnd = new WindowInteropHelper(this).Handle;
            IntPtr trayHwnd = FindWindow("Shell_TrayWnd", null);

            _taskbarTop = GetTaskbarTopDip(screenHeight);

            double[] oldWindowPile = (double[])_windowPile.Clone();

            for (int x = 0; x < _surfaceY.Length; x++)
                _surfaceY[x] = _taskbarTop;

            _visibleWindows.Clear();
            _isFullscreenCovered = false;

            int physW = (int)(screenWidth * _dpiX);
            int physH = (int)(screenHeight * _dpiY);

            EnumWindows((hWnd, lParam) =>
            {
                if (hWnd == myHwnd || hWnd == trayHwnd || !IsWindowVisible(hWnd) || IsIconic(hWnd))
                    return true;

                int exStyle = GetWindowLong(hWnd, GWL_EXSTYLE);
                if ((exStyle & WS_EX_TOOLWINDOW) != 0)
                    return true;

                if (DwmGetWindowAttribute(hWnd, DWMWA_CLOAKED, out int cloaked, sizeof(int)) == 0 && cloaked != 0)
                    return true;

                if (IsVisualStudioOrDevWindow(hWnd))
                    return true;

                if (GetWindowRect(hWnd, out RECT r))
                {
                    int w = r.Right - r.Left;
                    int h = r.Bottom - r.Top;

                    if (w > 120 && h > 80 && r.Right > r.Left && r.Bottom > r.Top && r.Bottom > 0 && r.Top < physH)
                    {
                        bool coversScreen = (r.Left <= 8 && r.Top <= 8 && r.Right >= physW - 8 && r.Bottom >= physH - 60);
                        if (IsZoomed(hWnd) || coversScreen)
                        {
                            _isFullscreenCovered = true;
                        }

                        _visibleWindows.Add(r);
                    }
                }

                return true;
            }, IntPtr.Zero);

            bool[] surfaceSet = new bool[_surfaceY.Length];

            foreach (var r in _visibleWindows)
            {
                int startX = Math.Max(0, (int)(r.Left / _dpiX));
                int endX = Math.Min(_surfaceY.Length - 1, (int)(r.Right / _dpiX));
                double topDip = r.Top / _dpiY;

                if (topDip > 10 && topDip < _taskbarTop)
                {
                    for (int x = startX; x <= endX; x++)
                    {
                        if (!surfaceSet[x] || topDip < _surfaceY[x])
                        {
                            _surfaceY[x] = topDip;
                            surfaceSet[x] = true;
                        }
                    }
                }
            }

            if (_prevSurfaceY.Length != _surfaceY.Length)
                _prevSurfaceY = new double[_surfaceY.Length];

            for (int x = 0; x < _surfaceY.Length; x++)
            {
                if (_prevSurfaceY[x] > 0 && _surfaceY[x] > _prevSurfaceY[x] + 5 && oldWindowPile[x] > 0.5)
                {
                    double oldTopY = _prevSurfaceY[x] - oldWindowPile[x];
                    if (x % 2 == 0 && _fallingChunks.Count < 900)
                    {
                        _fallingChunks.Add(new FallingChunk
                        {
                            X = x,
                            Y = Math.Max(0, oldTopY + (_rng.NextDouble() * 18.0 - 9.0)),
                            Vy = 6.2 + _rng.NextDouble() * 4.2,
                            Vx = (_rng.NextDouble() - 0.5) * 1.4,
                            Amount = oldWindowPile[x] * 1.45,
                            ExactToFloor = false
                        });
                    }

                    _windowPile[x] = 0;
                }
                else if (_prevSurfaceY[x] > 0 && _surfaceY[x] < _prevSurfaceY[x] - 5)
                {
                    _windowPile[x] = 0;
                }

                if (_surfaceY[x] >= _taskbarTop - 1)
                {
                    _windowPile[x] = 0;
                }

                _prevSurfaceY[x] = _surfaceY[x];
            }

            // Όταν κλείνει το παράθυρο, κάθε σκέτη χιονόμπαλα πάνω του πέφτει κάτω διάσπαρτα
            for (int i = _placedBalls.Count - 1; i >= 0; i--)
            {
                PlacedBall pb = _placedBalls[i];
                int col = Math.Max(0, Math.Min(_surfaceY.Length - 1, (int)pb.X));
                bool stillHasWindowAtCol = _surfaceY[col] < _taskbarTop - 1;

                if (pb.OnWindow && !stillHasWindowAtCol)
                {
                    int span = Math.Max(5, (int)Math.Ceiling(pb.Radius * 0.75));
                    SpawnFallingSnowFromWindowItem(col, span, pb.Y, pb.Radius * 0.9);
                    _placedBalls.RemoveAt(i);
                }
            }

            // Όταν κλείνει το παράθυρο, κάθε χιονάνθρωπος πάνω του πέφτει κάτω διάσπαρτα
            for (int i = _snowmen.Count - 1; i >= 0; i--)
            {
                Snowman sm = _snowmen[i];
                int col = Math.Max(0, Math.Min(_surfaceY.Length - 1, (int)sm.CenterX));
                bool stillHasWindowAtCol = _surfaceY[col] < _taskbarTop - 1;

                if (sm.OnWindow && !stillHasWindowAtCol)
                {
                    int span = Math.Max(8, (int)(20 * sm.Scale));
                    SpawnFallingSnowFromWindowItem(col, span, sm.BaseY - 24 * sm.Scale, sm.SnowAmount);
                    _snowmen.RemoveAt(i);
                }
            }
        }

        private bool IsInsideWindowBody(double xDip, double yDip)
        {
            double px = xDip * _dpiX;
            double py = yDip * _dpiY;
            double borderAllowance = 12 * _dpiY;

            for (int i = 0; i < _visibleWindows.Count; i++)
            {
                RECT r = _visibleWindows[i];
                if (px >= r.Left && px <= r.Right && py > r.Top + borderAllowance && py < r.Bottom)
                {
                    return true;
                }
            }
            return false;
        }

        private void DrawSnowman(Snowman sm)
        {
            double s = sm.Scale * 1.18;
            double rBottom = 14 * s;
            double rMid = 10 * s;
            double rHead = 7 * s;

            double yBottom = sm.BaseY - rBottom;
            double yMid = yBottom - rBottom - rMid * 0.85;
            double yHead = yMid - rMid - rHead * 0.85;

            var bottomBall = new Ellipse
            {
                Width = rBottom * 2,
                Height = rBottom * 2,
                Fill = Brushes.Snow,
                Stroke = Brushes.LightBlue,
                StrokeThickness = 1
            };
            Canvas.SetLeft(bottomBall, sm.CenterX - rBottom);
            Canvas.SetTop(bottomBall, yBottom - rBottom);
            SnowCanvas.Children.Add(bottomBall);

            var midBall = new Ellipse
            {
                Width = rMid * 2,
                Height = rMid * 2,
                Fill = Brushes.Snow,
                Stroke = Brushes.LightBlue,
                StrokeThickness = 1
            };
            Canvas.SetLeft(midBall, sm.CenterX - rMid);
            Canvas.SetTop(midBall, yMid - rMid);
            SnowCanvas.Children.Add(midBall);

            var headBall = new Ellipse
            {
                Width = rHead * 2,
                Height = rHead * 2,
                Fill = Brushes.Snow,
                Stroke = Brushes.LightBlue,
                StrokeThickness = 1
            };
            Canvas.SetLeft(headBall, sm.CenterX - rHead);
            Canvas.SetTop(headBall, yHead - rHead);
            SnowCanvas.Children.Add(headBall);

            foreach (int dx in new[] { -1, 1 })
            {
                var eye = new Ellipse
                {
                    Width = 2.0 * s,
                    Height = 2.0 * s,
                    Fill = Brushes.Black
                };
                Canvas.SetLeft(eye, sm.CenterX + dx * 2.6 * s - 1.0 * s);
                Canvas.SetTop(eye, yHead - 1.5 * s);
                SnowCanvas.Children.Add(eye);
            }

            var nose = new Polygon
            {
                Points = new PointCollection
                {
                    new Point(sm.CenterX, yHead + 0.4 * s),
                    new Point(sm.CenterX + 6.5 * s, yHead + 1.6 * s),
                    new Point(sm.CenterX, yHead + 2.8 * s)
                },
                Fill = Brushes.OrangeRed
            };
            SnowCanvas.Children.Add(nose);

            for (int b = -1; b <= 1; b++)
            {
                var btn = new Ellipse
                {
                    Width = 2.0 * s,
                    Height = 2.0 * s,
                    Fill = Brushes.DimGray
                };
                Canvas.SetLeft(btn, sm.CenterX - 1.0 * s);
                Canvas.SetTop(btn, yMid + b * 3.6 * s);
                SnowCanvas.Children.Add(btn);
            }
        }

        private void OnTick(object? sender, EventArgs e)
        {
            double width = ActualWidth > 0 ? ActualWidth : SystemParameters.PrimaryScreenWidth;
            double height = ActualHeight > 0 ? ActualHeight : SystemParameters.PrimaryScreenHeight;
            if (width <= 0 || height <= 0 || _floorPile.Length == 0 || _surfaceY.Length == 0)
                return;

            UpdateSurfaces(width, height);

            SnowCanvas.Children.Clear();

            if (_isFullscreenCovered)
                return;

            // 1. Κανονικές νιφάδες χιονιού
            for (int i = 0; i < _flakes.Count; i++)
            {
                Flake f = _flakes[i];
                f.Y += f.Speed;
                f.X += Math.Sin(f.Y * 0.015 + i) * 0.25;

                int xIndex = ((int)f.X % _floorPile.Length + _floorPile.Length) % _floorPile.Length;
                double floorTopY = _taskbarTop - _floorPile[xIndex];
                bool hasWindowAboveFloor = _surfaceY[xIndex] < _taskbarTop - 1;
                double activePile = hasWindowAboveFloor ? _windowPile[xIndex] : _floorPile[xIndex];
                double topOfSnowY = _surfaceY[xIndex] - activePile;

                if (f.Y >= floorTopY - 2 && f.Y <= _taskbarTop + 14)
                {
                    AddFloorSpread(xIndex, 2.2, 13);
                    f.X = _rng.Next(0, (int)width);
                    f.Y = _rng.Next(-80, -10);
                }
                else if (hasWindowAboveFloor && f.Y >= topOfSnowY - 2 && f.Y <= _surfaceY[xIndex] + 12)
                {
                    AddWindowSpread(xIndex, 1.8, 12);
                    f.X = _rng.Next(0, (int)width);
                    f.Y = _rng.Next(-80, -10);
                }
                else if (IsInsideWindowBody(f.X, f.Y))
                {
                    if (f.Y < topOfSnowY)
                    {
                        var flakeShape = new Ellipse
                        {
                            Width = f.Size,
                            Height = f.Size,
                            Fill = Brushes.White,
                            Opacity = 0.9
                        };
                        Canvas.SetLeft(flakeShape, f.X);
                        Canvas.SetTop(flakeShape, f.Y);
                        SnowCanvas.Children.Add(flakeShape);
                    }
                    else
                    {
                        f.X = _rng.Next(0, (int)width);
                        f.Y = _rng.Next(-80, -10);
                    }
                }
                else if (f.Y >= height)
                {
                    f.X = _rng.Next(0, (int)width);
                    f.Y = _rng.Next(-80, -10);
                }
                else
                {
                    var flakeShape = new Ellipse
                    {
                        Width = f.Size,
                        Height = f.Size,
                        Fill = Brushes.White,
                        Opacity = 0.9
                    };
                    Canvas.SetLeft(flakeShape, f.X);
                    Canvas.SetTop(flakeShape, f.Y);
                    SnowCanvas.Children.Add(flakeShape);
                }

                _flakes[i] = f;
            }

            // 2. Κομμάτια που πέφτουν (παίρνουν και λίγο ύψος και πλάτος κάτω, πιο ομοιόμορφα)
            for (int i = _fallingChunks.Count - 1; i >= 0; i--)
            {
                FallingChunk c = _fallingChunks[i];
                c.Y += c.Vy;
                c.Vy += 0.14;
                c.X += c.Vx;

                int idx = Math.Max(0, Math.Min(_floorPile.Length - 1, (int)c.X));
                bool hasShorterWindowBehind = !c.ExactToFloor && _surfaceY[idx] < _taskbarTop - 1;
                double targetTopY = hasShorterWindowBehind
                    ? _surfaceY[idx] - _windowPile[idx]
                    : _taskbarTop - _floorPile[idx];

                if (c.Y >= targetTopY || c.Y >= _taskbarTop)
                {
                    if (hasShorterWindowBehind)
                    {
                        bool[] winMask = new bool[_windowPile.Length];
                        for (int x = 0; x < _windowPile.Length; x++)
                            winMask[x] = _surfaceY[x] < _taskbarTop - 1;

                        double cappedAmount = Math.Min(c.Amount * 1.25, 24.0);
                        AddPileToTarget(_windowPile, idx, cappedAmount, 22, winMask);
                    }
                    else
                    {
                        AddExactFloorAmount(idx, c.Amount * 1.25, 26);
                    }

                    _fallingChunks.RemoveAt(i);
                }
                else
                {
                    var chunkShape = new Ellipse
                    {
                        Width = 4.5,
                        Height = 4.5,
                        Fill = Brushes.Snow,
                        Opacity = 0.95
                    };
                    Canvas.SetLeft(chunkShape, c.X);
                    Canvas.SetTop(chunkShape, c.Y);
                    SnowCanvas.Children.Add(chunkShape);
                    _fallingChunks[i] = c;
                }
            }

            // 3Α. Στρωμένο χιόνι πάνω από το taskbar
            for (int x = 0; x < _floorPile.Length; x += 2)
            {
                double pileHeight = _floorPile[x];
                if (pileHeight > 0.5)
                {
                    double topY = _taskbarTop - pileHeight;

                    var bodyRect = new Rectangle
                    {
                        Width = 2.4,
                        Height = pileHeight,
                        Fill = Brushes.Snow
                    };
                    Canvas.SetLeft(bodyRect, x);
                    Canvas.SetTop(bodyRect, topY);
                    SnowCanvas.Children.Add(bodyRect);

                    var capLine = new Line
                    {
                        X1 = x,
                        Y1 = topY,
                        X2 = x + 2.4,
                        Y2 = topY,
                        Stroke = Brushes.White,
                        StrokeThickness = 1.2
                    };
                    SnowCanvas.Children.Add(capLine);
                }
            }

            // 3Β. Στρωμένο χιόνι πάνω στα ενεργά παράθυρα
            for (int x = 0; x < _windowPile.Length; x += 2)
            {
                double pileHeight = _windowPile[x];
                if (pileHeight > 0.5 && _surfaceY[x] < _taskbarTop - 1)
                {
                    double baseY = _surfaceY[x];
                    double topY = baseY - pileHeight;

                    var bodyRect = new Rectangle
                    {
                        Width = 2.4,
                        Height = pileHeight,
                        Fill = Brushes.Snow
                    };
                    Canvas.SetLeft(bodyRect, x);
                    Canvas.SetTop(bodyRect, topY);
                    SnowCanvas.Children.Add(bodyRect);

                    var capLine = new Line
                    {
                        X1 = x,
                        Y1 = topY,
                        X2 = x + 2.4,
                        Y2 = topY,
                        Stroke = Brushes.White,
                        StrokeThickness = 1.2
                    };
                    SnowCanvas.Children.Add(capLine);
                }
            }

            // 4. Πατημένο αριστερό κλικ: smooth κίνηση και σταδιακή συλλογή χιονιού όσο ακουμπάει χιόνι
            if (_holdingBall)
            {
                Point targetPos = GetCurrentPointerPosition();
                _smoothBallPos = new Point(
                    _smoothBallPos.X + (targetPos.X - _smoothBallPos.X) * 0.65,
                    _smoothBallPos.Y + (targetPos.Y - _smoothBallPos.Y) * 0.65
                );

                Point cur = _smoothBallPos;
                int reachRadius = (int)Math.Ceiling(_ballRadius + 6);
                int minIdx = Math.Max(0, (int)(cur.X - reachRadius));
                int maxIdx = Math.Min(_floorPile.Length - 1, (int)(cur.X + reachRadius));

                if (_ballRadius < 35)
                {
                    double radiusGainThisTick = 0;

                    for (int idx = minIdx; idx <= maxIdx; idx++)
                    {
                        if (_ballRadius + radiusGainThisTick >= 35) break;

                        bool hasWin = _surfaceY[idx] < _taskbarTop - 1;
                        double[] targetArr = hasWin ? _windowPile : _floorPile;
                        double pileAtIdx = targetArr[idx];
                        if (pileAtIdx <= 0.2) continue;

                        double snowTopY = _surfaceY[idx] - pileAtIdx;
                        double snowBottomY = _surfaceY[idx];

                        double closestY = Math.Max(snowTopY, Math.Min(snowBottomY, cur.Y));
                        double dx = idx - cur.X;
                        double dy = closestY - cur.Y;
                        double distSq = dx * dx + dy * dy;
                        double touchRadius = _ballRadius + 3.0;

                        if (distSq <= touchRadius * touchRadius)
                        {
                            double dist = Math.Sqrt(distSq);
                            double proximity = 1.0 - Math.Min(1.0, dist / Math.Max(1.0, touchRadius));
                            double taken = Math.Min(pileAtIdx, 0.35 * (0.35 + 0.65 * proximity));
                            targetArr[idx] -= taken;
                            radiusGainThisTick += taken * 0.04;
                        }
                    }

                    _ballRadius = Math.Min(35, _ballRadius + radiusGainThisTick);
                }

                var holdingBallShape = new Ellipse
                {
                    Width = _ballRadius * 2,
                    Height = _ballRadius * 2,
                    Fill = Brushes.AliceBlue,
                    Stroke = Brushes.White,
                    StrokeThickness = 1.2,
                    IsHitTestVisible = false
                };
                Canvas.SetLeft(holdingBallShape, cur.X - _ballRadius);
                Canvas.SetTop(holdingBallShape, cur.Y - _ballRadius);
                SnowCanvas.Children.Add(holdingBallShape);
            }

            // 4Β. Πατημένο δεξί κλικ: εικόνα εκχιονιστικού με smooth κίνηση και αλλαγή κατεύθυνσης
            if (_plowingSnow)
            {
                Point targetPlowPos = GetCurrentPointerPosition();
                _smoothPlowPos = new Point(
                    _smoothPlowPos.X + (targetPlowPos.X - _smoothPlowPos.X) * 0.38,
                    _smoothPlowPos.Y + (targetPlowPos.Y - _smoothPlowPos.Y) * 0.38
                );

                Point plowCur = _smoothPlowPos;
                PlowSnowAt(plowCur);

                double plowWidth = 88;
                double plowHeight = 46;
                var plowImg = new Image
                {
                    Source = _plowImageSource ?? LoadPlowImage(),
                    Width = plowWidth,
                    Height = plowHeight,
                    Stretch = Stretch.Uniform,
                    RenderTransformOrigin = new Point(0.5, 0.5),
                    RenderTransform = new ScaleTransform(_plowFacingLeft ? -1.0 : 1.0, 1.0),
                    IsHitTestVisible = false
                };
                RenderOptions.SetBitmapScalingMode(plowImg, BitmapScalingMode.Fant);
                Canvas.SetLeft(plowImg, plowCur.X - plowWidth * 0.5);
                Canvas.SetTop(plowImg, plowCur.Y - plowHeight * 0.5);
                SnowCanvas.Children.Add(plowImg);
            }

            // 5. Τοποθετημένες χιονόμπαλες
            foreach (var pb in _placedBalls)
            {
                var placedShape = new Ellipse
                {
                    Width = pb.Radius * 2,
                    Height = pb.Radius * 2,
                    Fill = Brushes.Snow,
                    Stroke = Brushes.LightBlue,
                    StrokeThickness = 1
                };
                Canvas.SetLeft(placedShape, pb.X - pb.Radius);
                Canvas.SetTop(placedShape, pb.Y - pb.Radius);
                SnowCanvas.Children.Add(placedShape);
            }

            // 6. Χιονάνθρωποι
            foreach (var sm in _snowmen)
            {
                DrawSnowman(sm);
            }
        }
    }
}