"""Rebuild the two counting figures. Requires the reportlab package."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import sqrt
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
pdfmetrics.registerFont(TTFont("VeraBd","VeraBd.ttf"))
pdfmetrics.registerFont(TTFont("VeraIt","VeraIt.ttf"))
ink,sea,hot,pale,dim='#182E43','#00766E','#B44522','#E3F2F1','#577487'
def rect(x,y,w,h,col):
    can.setFillColor(HexColor(col))
    can.rect(x,y,w,h,stroke=0,fill=1)
def line(x,y,u,v,col='#B7C9D1',width=.6):
    can.setLineWidth(width)
    can.setStrokeColor(HexColor(col))
    can.line(x,y,u,v)
def text(x,y,s,col=ink,size=10,face="VeraBd"):
    can.setFillColor(HexColor(col))
    can.setFont(face,size)
    can.drawCentredString(x,y,str(s))
def circle(x,y,r,col):
    can.setFillColor(HexColor(col))
    can.circle(x,y,r,stroke=0,fill=1)
from counts import term
import json
from pathlib import Path
data=json.loads(Path("counts.json").read_text())
can=Canvas("count-scale.pdf",initialFontName="VeraBd",pagesize=(464,129))
for j,n in enumerate([15,16,18]):
    A,B=[data[str(n)][w] for w in ['numerator','denominator']]
    x0=16+152*j
    vals=[term(A,B,i-2) for i in range(20,121)]
    top=max(vals)
    xx=lambda i: x0+118*i/100
    yy=lambda v: 20+79*v/top
    text(x0+59,115,'n = '+str(n),ink,10)
    text(x0+59,102,'max '+str(top),dim,8)
    for h in range(3):line(x0,yy(h*top/2),x0+118,yy(h*top/2))
    for m in (20,70,120):
        text(xx(m-20),7,m,dim,8)
    for i,v in enumerate(vals):
        co=sea if i%2==0 else hot
        if i>=2:line(xx(i-2),yy(vals[i-2]),xx(i),yy(v),co,1)
        circle(xx(i),yy(v),.85,co)
can.showPage();can.save()
can=Canvas("count-signal.pdf",initialFontName="VeraBd",pagesize=(464,99))
# A three-cycle on one column. Shift by 8 rotates the nonconstant triple.
for r,lab in enumerate(['g','D(8) g','D(16) D(8) g']):
    yy=76-27*r
    text(59,yy,lab,dim,9)
    pat=[0,1,1]*20
    def delta(p,h):return [a^b for a,b in zip(p,p[h:])]
    if r:pat=delta(pat,1)
    if r>1:pat=delta(pat,2)
    for j in range(15):
        x=117+j*22
        rect(x,yy-6,20,18,sea if pat[j] else '#E3F0EF')
        text(x+10,yy,pat[j],'#FFFFFF' if pat[j] else ink,9)
        if r==2 and j%3==0:line(x,10,x+64,10,hot,1.5)
can.showPage();can.save()
