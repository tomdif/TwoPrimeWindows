#!/usr/bin/env python3
"""Typeset the note, draw exact examples, and check the finished PDF.

Run python3 paper/build.py from any directory. Requires tectonic, pypdf,
pdfplumber and ReportLab. No external fonts, images or source PDFs are used.
"""
from io import BytesIO
import json
from pathlib import Path
import re
import shutil
import subprocess

import pdfplumber
from pypdf import PdfReader, PdfWriter
from pypdf.annotations import Link
from reportlab.lib.colors import HexColor, white
from reportlab.pdfgen import canvas

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / "_build" / "pdf"
BASE = WORK / "windows.pdf"
OUT = ROOT / "output" / "pdf" / "Two_Prime_Windows.pdf"
CONTENTS = json.loads((ROOT / "paper" / "contents.json").read_text(encoding="utf-8"))
REPO = "https://github.com/tomdif/TwoPrimeWindows"
SECTIONS = {
    1:"Optimal sampling", 7:"Information in rows", 11:"Rational inputs",
    14:"The three fixed thirds", 18:"Sharp recurrent windows",
    23:"Uniform certificates", 28:"General resolutions",
    30:"Global sampling and dense readings", 36:"Proof guide and references"
}
SOURCES = {
    2: "https://arxiv.org/pdf/1609.07802#page=2",
    3: "https://arxiv.org/abs/1302.2486",
    4: "https://arxiv.org/pdf/0706.0223#page=4",
    5: "https://arxiv.org/abs/math/0412447",
    6: ("https://github.com/primitiveprime/TwinGoldFqt/blob/"
        "67d6ad6bf08ec995e388916cc9f79ba55e717019/TwinGoldFqt.pdf"),
    7: "https://arxiv.org/abs/1210.2478",
    8: "https://www.mat.univie.ac.at/~mathias/characterizingsequences03-10-13.pdf",
}
W, H = 612, 792
LEFT, RIGHT = 65.52, 546.48
INK, TEAL, QUIET, PALE, GRID, GREEN, RED, SAND = [
    HexColor(t) for t in ("#112D42","#00695C","#4A6474","#F0F4F7",
                           "#C3D3DB","#E0F2EA","#973F27","#F7E8E1")]


def label(c, x, y, text, size=9, color=QUIET, bold=False, align="left"):
    c.setFillColor(color)
    c.setFont("Helvetica-Bold" if bold else "Helvetica",size)
    draw = {"left":c.drawString,"center":c.drawCentredString,"right":c.drawRightString}
    draw[align](x,y,text)


def rule(c,x,y,x1,y1,color=GRID,width=0.55):
    c.setStrokeColor(color)
    c.setLineWidth(width)
    c.line(x,y,x1,y1)


def band(c,x,y,w,h,color):
    c.setFillColor(color)
    c.rect(x,y,w,h,stroke=0,fill=1)


def frame(c,i):
    # All coordinates are in PDF points.
    label(c,LEFT,751,"TWO-PRIME WINDOWS",8.5,INK,True)
    label(c,RIGHT-94,751,"PROOF GUIDE",8.2,TEAL,True,"right")
    label(c,RIGHT,751,"REFERENCES",8.2,TEAL,True,"right")
    rule(c,RIGHT-81,749,RIGHT-81,758)
    rule(c,LEFT,741,RIGHT,741)
    rule(c,LEFT,741,LEFT+(RIGHT-LEFT)*i/len(CONTENTS),741,TEAL,1.65)
    rule(c,LEFT,52,RIGHT,52)
    label(c,LEFT,34,"tomdif   /   13 December 2026",8.4)
    section=next(v for k,v in reversed(list(SECTIONS.items())) if k<=i)
    label(c,306,34,section,8.5,QUIET,False,"center")
    label(c,RIGHT,34,f"{i:02d}   /   {len(CONTENTS):02d}",8.5,TEAL,True,"right")


def thirds(c):
    label(c,LEFT,202,"ONE TEST AT MODULUS 12",9,TEAL,True)
    label(c,RIGHT,202,"Only 5, 6 and 7 give a positive answer.",9,QUIET,False,"right")
    start = LEFT+11
    step = (RIGHT-LEFT-22)/12
    for j in range(3):
        band(c,start+4*j*step,155,4*step,28,GREEN if j==1 else PALE)
    for j in range(13):
        x = start + j*step
        inside = 4 < j < 8
        c.setFillColor(TEAL if inside else white)
        c.setStrokeColor(TEAL if 4 <= j <= 8 else QUIET)
        c.setLineWidth(1.3 if 4<=j<=8 else .75)
        c.circle(x,169,4.5 if inside else 3,stroke=1,fill=1)
        label(c,x,140,"0" if j==12 else str(j),9,TEAL if inside else QUIET,inside,"center")
    label(c,LEFT,118,"The two ends represent the same point on the circle.",8.6)


def lifts(c):
    label(c,LEFT,252,"FOURTEEN CANDIDATES",9,TEAL,True)
    label(c,RIGHT,252,"A filled cell marks a positive test.",9,QUIET,False,"right")
    x0, step = LEFT+63, (RIGHT-LEFT-63)/14
    for k in range(14):
        x = x0 + k*step
        b = 1+54*k
        label(c,x+step/2,228,str(b),8.6,INK,True,"center")
        hits = 0
        for j,m in enumerate((756,252,84)):
            y = 200-24*j
            if k == 0:
                label(c,LEFT,y+6,f"q = {m}",9,QUIET,True)
            middle = m < 3*(b%m) < 2*m
            hits += middle
            band(c,x+1,y,step-2,20,TEAL if middle else PALE)
            if middle:
                label(c,x+step/2,y+6,"+",11,white,True,"center")
        assert (hits==0)==(k==0)
    label(c,LEFT,127,"The first column is the only one with three negative answers.",9,TEAL,True)


def tree(c):
    label(c,LEFT,208,"ONE BIT PER STEP",9,TEAL,True)
    label(c,LEFT,186,"B = 6    /    C = 2    /    s = 3",9,QUIET,True)
    label(c,LEFT,161,"Stay at the same integer or jump",9)
    label(c,LEFT,147,"across zero by the current modulus.",9)
    label(c,LEFT,125,"Four paths survive two transitions.",9,TEAL)
    nodes = [[(310,165,"1")],[(392,193,"1"),(392,137,"-11")],
             [(491,207,"1"),(491,181,"-71"),(491,151,"-11"),(491,125,"61")]]
    for parents, children in zip(nodes,nodes[1:]):
        for j,(x,y,_) in enumerate(parents):
            for k in (0,1):
                xx,yy,_ = children[2*j+k]
                rule(c,x,y,xx,yy,TEAL if k else GRID,1)
    for col in nodes:
        for x,y,t in col:
            band(c,x-20,y-9,40,18,GREEN)
            label(c,x,y-3,t,9,TEAL,True,"center")
    for x,t in ((310,12),(392,72),(491,432)):
        label(c,x,225,f"mod {t}",8.4,QUIET,False,"center")


def survivors(c):
    label(c,LEFT,312,"THE FIRST TWO RECTANGLES",9,TEAL,True)
    label(c,LEFT,292,"At Q = 432 only two of the positive shifts occur at the half turn. At Q = 864 all three do.",9)
    x0 = LEFT + 97
    step = (RIGHT-x0)/7
    for i,delta in enumerate((-4,-2,-1,0,1,2,4)):
        label(c,x0+step*(i+0.5),263,f"{delta:+d}" if delta else "0",9,INK,True,"center")
    for j,q in enumerate((432,864)):
        y = 226-34*j
        label(c,LEFT,y+8,f"Q = {q}",9.4,QUIET,True)
        for i,delta in enumerate((-4,-2,-1,0,1,2,4)):
            x = x0+step*i
            entry = q//2+delta
            hit = q==432 and abs(delta)==4
            band(c,x+1,y,step-2,26,SAND if hit else GREEN)
            label(c,x+step/2,y+9,str(entry),9.5,RED if hit else TEAL,True,"center")
    label(c,LEFT,163,"Green entries miss a third. The two red entries already visit all three thirds.",9)
    qlist = (27, 8, 16)
    assert [220 % m for m in qlist] == [4, 4, 12]
    label(c,LEFT,139,"For instance, 220 gives 4/27, 1/2 and 3/4 at the moduli 27, 8 and 16, respectively.",9)

def growth(c):
    label(c,LEFT,154,"RECURRENCE FOR THIRDS",8.5,TEAL,True)
    label(c,LEFT,134,"p = 7, 11, 13",9,QUIET)
    for j,(p,v) in enumerate(((7,8),(11,5),(13,12))):
        y = 176-j*24
        label(c,307,y+2,f"p = {p}",8.5,QUIET,True,"right")
        for k in range(v):
            band(c,322+16*k,y,13,12,TEAL)
        label(c,327+16*v,y+2,str(v),9,INK,True)


def base_pdf():
    if not shutil.which("tectonic"):
        raise SystemExit("Install tectonic and ensure it is on PATH.")
    WORK.mkdir(exist_ok=True,parents=True)
    OUT.parent.mkdir(exist_ok=True,parents=True)
    subprocess.run(["tectonic","--keep-logs","--outdir",str(WORK),
                    "paper/windows.tex"], cwd=ROOT, check=True)
    log = (WORK/"windows.log").read_text(encoding="utf-8", errors="replace")
    trouble = [s for s in log.splitlines() if
               "Overfull" in s or "Missing character" in s or s.startswith("!")]
    if trouble:
        raise ValueError(trouble[:8])


def overlay():
    src=PdfReader(BASE)
    assert len(src.pages)==len(CONTENTS)
    buf=BytesIO()
    c=canvas.Canvas(buf,pagesize=(W,H),invariant=1,pageCompression=1)
    figures = {1:thirds,4:lifts,7:tree,17:survivors,29:growth}
    for i in range(1,len(CONTENTS)+1):
        frame(c,i)
        if i in figures:
            figures[i](c)
        c.showPage()
    c.save()
    buf.seek(0)
    layers=PdfReader(buf)
    out=PdfWriter()
    for i,page in enumerate(src.pages):
        page.merge_page(layers.pages[i])
        out.add_page(page)
    for i,(title,_) in enumerate(CONTENTS):
        if i+1 in SECTIONS:
            parent=out.add_outline_item(SECTIONS[i+1],i,bold=True)
        out.add_outline_item(title,i,parent=parent)
        for rect,target in [((63,744,215,767),1), ((369,744,461,767),36),
                            ((469,744,552,767),38)]:
            out.add_annotation(i,Link(rect=rect,target_page_index=target-1))
        out.add_annotation(i,Link(rect=(62,26,202,48),url=REPO))
    with pdfplumber.open(BASE) as document:
        for n,p in enumerate(document.pages,1):
            words=p.extract_words()
            for j,w in enumerate(words):
                x0,x1,y0,y1=w["x0"],w["x1"],H-w["bottom"],H-w["top"]
                if n==38 and x0<85 and re.fullmatch(r"\[[2-8]\]",w["text"]):
                    uri=SOURCES[int(w["text"][1])]
                    out.add_annotation(n-1,Link(rect=(63,y0-14,548,y1+2),url=uri))
                elif n!=38 and re.fullmatch(r"\[[1-8]\][\.,]?",w["text"]):
                    out.add_annotation(n-1,Link(rect=(x0,y0-2,x1,y1+2),target_page_index=37))
                if w["text"].lower()=="page" and j+1<len(words):
                    other=words[j+1]
                    m=re.fullmatch(r"(\d+)[.,]?",other["text"])
                    if m and 1<=int(m[1])<=len(CONTENTS) and other["x0"]>x0:
                        out.add_annotation(n-1,Link(rect=(x0,y0-2,other["x1"],y1+2),
                                           target_page_index=int(m[1])-1))
        for w in document.pages[35].extract_words():
            if w["x0"]<81:
                m=re.fullmatch(r"(\d+)[–-](\d+)",w["text"])
                if m:
                    y=H-w["top"]
                    out.add_annotation(35,Link(rect=(64,y-11,126,y+2),target_page_index=int(m[1])-1))
    out.add_metadata({"/Title":"How many tests force an integer?",
                      "/Author":"tomdif",
                      "/Subject":"Optimal sampling, hidden information and sharp recurrence",
                      "/Keywords":"profinite integers, arithmetic dynamics, modular residues, Lean"})
    out.page_mode="/UseOutlines"
    out.write(OUT)
    with pdfplumber.open(OUT) as doc:
        assert len(doc.pages)==len(CONTENTS)
        for n,p in enumerate(doc.pages,1):
            words=p.extract_words()
            assert (p.width,p.height)==(W,H)
            assert all(57.5 < x["x0"] <= x["x1"] < 554.5 for x in words), n
            assert len(words)>115, n
            assert len(p.annots)>=4, n
        links=[x["uri"] for x in doc.pages[-1].hyperlinks]
        assert set(links)=={REPO,*SOURCES.values()},links
    print(OUT.relative_to(ROOT),len(src.pages),"pages",OUT.stat().st_size,"bytes")


if __name__=="__main__":
    base_pdf()
    overlay()
