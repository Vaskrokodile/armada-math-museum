import functools
import http.server
import pathlib
import socketserver
import threading
from playwright.sync_api import sync_playwright

MUSEUM_ROOT = pathlib.Path(r"E:\armada-math-museum")
DIST_DIR = MUSEUM_ROOT / "dist"
SCRATCH_DIR = pathlib.Path(
    r"C:\Users\kovax\.gemini\antigravity\brain\34f65bbc-6a34-4782-b52a-12436a85878c\scratch"
)


class QuietHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, format: str, *args: object) -> None:
        pass


def start_server(directory: pathlib.Path) -> tuple[socketserver.ThreadingTCPServer, int]:
    handler = functools.partial(QuietHandler, directory=str(directory))
    httpd = socketserver.ThreadingTCPServer(("127.0.0.1", 0), handler)
    httpd.daemon_threads = True
    port = httpd.server_address[1]
    t = threading.Thread(target=httpd.serve_forever, daemon=True)
    t.start()
    return httpd, port


def main() -> None:
    SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
    httpd, port = start_server(DIST_DIR)
    base = f"http://127.0.0.1:{port}"
    exe_cands = [
        r"E:\pw-browsers\chromium-1248\chrome-win64\chrome.exe",
        r"C:\Program Files\Google\Chrome\Application\chrome.exe",
    ]
    exe_path = next((c for c in exe_cands if pathlib.Path(c).exists()), None)

    try:
        with sync_playwright() as p:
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
            page = browser.new_page(viewport={"width": 1440, "height": 900})
            console_errors: list[str] = []
            page_errors: list[str] = []
            failed_urls: list[str] = []
            page.on("console", lambda m: console_errors.append(m.text) if m.type == "error" else None)
            page.on("pageerror", lambda err: page_errors.append(str(err)))
            page.on("requestfailed", lambda req: failed_urls.append(f"FAIL:{req.url}({req.failure})"))
            page.on("response", lambda res: failed_urls.append(f"HTTP{res.status}:{res.url}") if res.status >= 400 else None)

            # 1. Gallery landing page + scrolled grid check
            page.goto(base + "/", wait_until="networkidle")
            page.wait_for_timeout(1200)
            page.screenshot(path=str(SCRATCH_DIR / "qa_gallery_v2.png"), full_page=False)
            page.locator("#gallery-controls").scroll_into_view_if_needed()
            page.wait_for_timeout(1000)
            page.screenshot(path=str(SCRATCH_DIR / "qa_grid_v2.png"), full_page=False)

            # Check images loaded in viewport
            img_info = page.evaluate("""() => {
                const imgs = Array.from(document.querySelectorAll('img')).slice(0, 12);
                return imgs.map(i => ({ src: i.getAttribute('src'), complete: i.complete, w: i.naturalWidth }));
            }""")
            print("Gallery first-12 imgs:", [(x["src"], x["complete"], x["w"]) for x in img_info])
            assert all(x["complete"] and x["w"] > 0 for x in img_info), f"Broken gallery images: {img_info}"

            # 2. Yang-Mills R1.H1 detail exhibit + lower plaque view
            page.goto(base + "/#/exhibit/wpc-yang-mills-existence-and-mass-gap-r1-h1", wait_until="networkidle")
            page.wait_for_timeout(1200)
            katex_ym = page.locator(".katex").count()
            katex_err_ym = page.locator(".katex-error").count()
            print(f"Yang-Mills detail: .katex={katex_ym}, .katex-error={katex_err_ym}")
            assert katex_ym > 0 and katex_err_ym == 0
            page.screenshot(path=str(SCRATCH_DIR / "qa_yang_mills_v2.png"), full_page=False)
            page.evaluate("() => window.scrollTo({ top: 580, behavior: 'instant' })")
            page.wait_for_timeout(500)
            page.screenshot(path=str(SCRATCH_DIR / "qa_detail_lower_v2.png"), full_page=False)

            # 3. Weighing Matrix detail exhibit
            page.goto(base + "/#/exhibit/weighingmatrix-weighing-matrix-conjecture-r2-h1", wait_until="networkidle")
            page.wait_for_timeout(1400)
            katex_wm = page.locator(".katex").count()
            katex_err_wm = page.locator(".katex-error").count()
            print(f"Weighing Matrix detail: .katex={katex_wm}, .katex-error={katex_err_wm}")
            assert katex_wm > 0 and katex_err_wm == 0
            page.screenshot(path=str(SCRATCH_DIR / "qa_weighing_matrix_v2.png"), full_page=False)

            browser.close()
            if failed_urls:
                print("Failed/4xx URLs:", failed_urls)
            assert len(console_errors) == 0, f"Console errors: {console_errors} | URLs: {failed_urls}"
            assert len(page_errors) == 0, f"Page errors: {page_errors}"
            print("QA_SUCCESS: Zero console/page errors, images loaded, KaTeX rendered cleanly.")
    finally:
        httpd.shutdown()


if __name__ == "__main__":
    main()
