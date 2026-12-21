"""Add explicit Unicode text maps for the Fandol GB1 fonts in this XeLaTeX PDF.

Optional. PDF readers with Adobe-GB1 support already extract the correct text.
Usage: python embed_text.py input.pdf output.pdf  (pypdf 6, pdfminer.six)
"""
from pathlib import Path
import sys

from pdfminer.cmapdb import CMapDB
from pypdf import PdfReader, PdfWriter
from pypdf.generic import DecodedStreamObject, NameObject


def build_map(cids):
    mapping = CMapDB.get_unicode_map("Adobe-GB1")
    lines = [
        "/CIDInit /ProcSet findresource begin", "12 dict begin", "begincmap",
        "/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def",
        "/CMapName /Fandol-UTF16 def", "/CMapType 2 def",
        "1 begincodespacerange", "<0000> <FFFF>", "endcodespacerange",
    ]
    keys = sorted(cids)
    for offset in range(0, len(keys), 100):
        batch = keys[offset:offset + 100]
        lines.append(f"{len(batch)} beginbfchar")
        for cid in batch:
            dest = mapping.get_unichr(cid).encode("utf-16be").hex().upper()
            lines.append(f"<{cid:04X}> <{dest}>")
        lines.append("endbfchar")
    lines += ["endcmap", "CMapName currentdict /CMap defineresource pop",
              "end", "end", ""]
    result = DecodedStreamObject()
    result.set_data("\n".join(lines).encode("ascii"))
    return result.flate_encode()


def embed(source: Path, target: Path):
    if source.resolve() == target.resolve():
        raise ValueError("Choose a separate output path")
    pdf = PdfReader(source)
    writer = PdfWriter(clone_from=pdf)
    fonts, codes = {}, set()
    for page in writer.pages:
        gb1 = set()
        for name, obj in page["/Resources"]["/Font"].items():
            font = obj.get_object()
            if "/ToUnicode" in font or "Fandol" not in font["/BaseFont"]:
                continue
            info = font["/DescendantFonts"][0].get_object()["/CIDSystemInfo"]
            if (font["/Encoding"], info["/Registry"], info["/Ordering"]) != (
                "/Identity-H", "Adobe", "GB1"
            ):
                raise ValueError(font["/BaseFont"])
            gb1.add(name)
            fonts[obj.idnum] = font
        current = None
        for args, op in page.get_contents().operations:
            if op == b"Tf":
                current = args[0]
            if current not in gb1 or op not in (b"Tj", b"TJ"):
                continue
            for text in args[0] if op == b"TJ" else args:
                if not isinstance(text, (bytes, str)):
                    continue
                data = text if isinstance(text, bytes) else text.original_bytes
                if len(data) % 2:
                    raise ValueError("Expected two-byte Identity-H codes")
                codes.update(int.from_bytes(data[i:i + 2], "big")
                             for i in range(0, len(data), 2))
    if fonts:
        ref = writer._add_object(build_map(codes))
        for font in fonts.values():
            font[NameObject("/ToUnicode")] = ref
    writer.write(target)
    result = PdfReader(target)
    if (len(result.pages) != len(pdf.pages)
            or set(result.named_destinations) != set(pdf.named_destinations)
            or "多柱汉诺塔整塔最短路径" not in result.pages[0].extract_text()):
        raise ValueError("Postflight failed")
    print(f"{len(result.pages)} pages, {len(fonts)} GB1 fonts, {len(codes)} mapped codes")


if __name__ == "__main__":
    embed(Path(sys.argv[1]), Path(sys.argv[2]))
