from playwright.sync_api import Page


def visit(p: Page, anchor: str) -> None:
    p.goto(p.url.split("#", 1)[0] + "#" + anchor)
    p.locator(f'#results a[aria-current="true"][href="#{anchor}"]').wait_for(
        state="attached"
    )
