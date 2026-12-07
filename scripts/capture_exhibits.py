import functools
import http.server
import io
import json
import pathlib
import socketserver
import threading
import numpy as np
from PIL import Image
from playwright.sync_api import sync_playwright

MUSEUM_ROOT = pathlib.Path(r"E:\armada-math-museum")
DIST_DIR = MUSEUM_ROOT / "dist"
EXHIBITS_JSON = MUSEUM_ROOT / "src" / "data" / "exhibits.json"
OUT_DIR = MUSEUM_ROOT / "public" / "exhibits"


class QuietHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, format: str, *args: object) -> None:
        pass


def start_server(directory: pathlib.Path) -> tuple[socketserver.TCPServer, int]:
    handler = functools.partial(QuietHandler, directory=str(directory))
    httpd = socketserver.TCPServer(("127.0.0.1", 0), handler)
    port = httpd.server_address[1]
    t = threading.Thread(target=httpd.serve_forever, daemon=True)
    t.start()
    return httpd, port


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    exhibits = json.loads(EXHIBITS_JSON.read_text(encoding="utf-8"))
    httpd, port = start_server(DIST_DIR)
    url = f"http://127.0.0.1:{port}/?snapshot=1"

    try:
        with sync_playwright() as p:
            exe_cands = [
                r"E:\pw-browsers\chromium-1248\chrome-win64\chrome.exe",
                r"C:\Program Files\Google\Chrome\Application\chrome.exe",
            ]
            exe_path = next((c for c in exe_cands if pathlib.Path(c).exists()), None)
            browser = p.chromium.launch(
                headless=True,
                executable_path=exe_path,
                args=[
                    "--use-gl=angle",
                    "--use-angle=swiftshader",
                    "--enable-webgl",
                    "--ignore-gpu-blocklist",
                ],
            )
            page = browser.new_page(viewport={"width": 800, "height": 600})
            page.goto(url, wait_until="networkidle")
            page.wait_for_function("() => typeof window.__renderExhibit === 'function'", timeout=20000)

            min_std = 999.0
            min_bytes = 999999999
            for idx, ex in enumerate(exhibits, 1):
                slug = ex["slug"]
                ok = page.evaluate("slug => window.__renderExhibit(slug)", slug)
                assert ok, f"Failed to render slug {slug}"
                canvas_el = page.locator("canvas").first
                png_bytes = canvas_el.screenshot(type="png")
                img = Image.open(io.BytesIO(png_bytes)).convert("RGB")
                arr = np.asarray(img, dtype=np.float32)
                std = float(arr.std())
                min_std = min(min_std, std)
                out_file = OUT_DIR / f"{slug}.webp"
                img.save(out_file, format="WEBP", quality=88, method=6)
                sz = out_file.stat().st_size
                min_bytes = min(min_bytes, sz)
                if idx % 25 == 0 or idx == len(exhibits):
                    print(f"Captured {idx}/{len(exhibits)} exhibits (last={slug}.webp, std={std:.1f}, size={sz}B)", flush=True)

            browser.close()
            assert min_bytes > 3000, f"Detected suspiciously small plate ({min_bytes}B)"
            assert min_std > 5.0, f"Detected blank/flat WebGL render (min_std={min_std:.2f})"
            print(f"SUCCESS: Captured {len(exhibits)} Three.js sculpture plates (min_size={min_bytes}B, min_std={min_std:.1f})")
    finally:
        httpd.shutdown()


if __name__ == "__main__":
    main()
