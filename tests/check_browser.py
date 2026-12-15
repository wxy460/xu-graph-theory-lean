import argparse
import sys
from importlib import import_module
from pathlib import Path

from browser.common import visit
from playwright.sync_api import Page, sync_playwright

ROOT = Path(__file__).resolve().parents[1]
OFFLINE = (ROOT / "_site/targets.html").as_uri()
SCAN = (
    Path(__file__)
    .with_name("browser")
    .joinpath("render.js")
    .read_text(encoding="utf-8")
)


def render_all(p: Page) -> None:
    count = p.locator(".item").count()
    assert count == p.evaluate("db.targets.length") > 0
    panels = set()
    for start in range(0, count, 80):
        failures, names = p.evaluate(SCAN, [start, start + 80])
        assert not failures, failures[:10]
        panels.update(names)
    print(f"{count} entries, {len(panels)} figure groups", flush=True)


def navigation(p: Page) -> None:
    def browse():
        if p.locator("#mobileIndex").is_visible():
            p.locator("#mobileIndex").click()

    visit(p, "thm-1.3.2")
    assert "握手定理" in p.title()
    browse()
    p.fill("#q", "1.3.2")
    p.select_option("#kind", label="推论")
    p.locator('a[href="#cor-1.3.2"]').click()
    assert p.url.endswith("#cor-1.3.2") and "奇度点" in p.title()
    p.locator(".codebox summary").first.click()
    assert "Even" in p.locator(".codebox details pre").first.text_content()
    p.click("#progress")
    p.click("#dismiss")
    browse()
    p.click("#clear")
    p.select_option("#sec", value="7.3")
    p.select_option("#state", value="proved")
    p.locator('[href="#thm-7.3.3"]').click()
    assert "Cayley" in p.title()
    visit(p, "ex-1.1.3")
    assert p.locator(".diagram line").count() == 15
    p.click("#next")
    assert not p.url.endswith("#ex-1.1.3")
    p.click("#prev")
    assert p.url.endswith("#ex-1.1.3")
    assert p.locator(".diagram line").count() == 15


def local_document(p: Page) -> None:
    blank = p.context.new_page()
    blank.set_content(
        '<div style="height:1px;break-after:page"></div>' * 59 + "<div>.</div>"
    )
    data = blank.pdf()
    blank.close()
    requests = []
    p.on("request", lambda req: requests.append(req.url))
    p.set_input_files(
        "#pdf", {"name": "empty.pdf", "mimeType": "application/pdf", "buffer": data}
    )
    p.wait_for_selector("#viewer")
    src = p.locator("#reader").get_attribute("src")
    assert src.startswith("blob:") and "#page=19&" in src, src
    visit(p, "problem-1.5.12")
    assert "#page=56&" in p.locator("#reader").get_attribute("src")
    assert p.locator("#tab").get_attribute("href").endswith("#page=56")
    p.click("#closePdf")
    assert p.locator("#viewer").is_hidden()
    assert all(not address.startswith("http") for address in requests), requests


def cases(chapters):
    for chapter in chapters:
        module = import_module(f"browser.chapter{chapter}")
        for name, check in vars(module).items():
            if name.startswith("check_"):
                yield chapter, check


def run(browser, args, width: int, interactions: bool) -> None:
    context = browser.new_context(
        viewport={"width": width, "height": 950},
        color_scheme="dark" if width <= 680 else "light",
    )
    page = context.new_page()
    page.set_default_timeout(10000)
    errors = []
    page.on("pageerror", lambda error: errors.append(str(error)))
    current = "load"
    try:
        page.goto(
            args.url + "#problem-1.1.1", wait_until="domcontentloaded", timeout=90000
        )
        if "External Content Notice" in page.title():
            page.get_by_text("Open the page", exact=True).click(timeout=90000)
        page.wait_for_selector("#foot", state="attached", timeout=90000)
        version = page.locator("#version").text_content()
        print(width, version, flush=True)
        if args.revision:
            assert page.evaluate("db.rev").startswith(args.revision), version
        current = "render"
        render_all(page)
        assert not errors, errors
        current = "navigation"
        navigation(page)
        if args.url == OFFLINE:
            current = "PDF"
            local_document(page)
        assert not errors, errors
        if interactions:
            total = 0
            for chapter, check in cases(args.chapter or range(1, 8)):
                current = f"{chapter} {check.__name__}"
                print(current, flush=True)
                check(page)
                assert not errors, errors
                assert page.evaluate(
                    "document.documentElement.scrollWidth <= innerWidth"
                )
                total += 1
            assert total > 0
            print(f"{total} checks passed", flush=True)
    except Exception:
        print(width, current, page.url, errors[:5], file=sys.stderr)
        raise
    finally:
        context.close()


def main():
    if not __debug__:
        raise RuntimeError("Python assertions are disabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--channel", default=None)
    parser.add_argument("--width", type=int, action="append")
    parser.add_argument("--chapter", type=int, choices=range(1, 8), action="append")
    parser.add_argument("--revision")
    parser.add_argument("--url", default=OFFLINE)
    args = parser.parse_args()
    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(channel=args.channel)
        try:
            for width in args.width or (320, 1340):
                run(browser, args, width, bool(args.width) or width == 1340)
        finally:
            browser.close()


if __name__ == "__main__":
    main()
