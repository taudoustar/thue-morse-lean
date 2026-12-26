"""Rebuild the finite search figures. Requires the reportlab package."""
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

def t(v):
    return v.bit_count()%2
can=Canvas("minima-split.pdf",initialFontName="VeraBd",pagesize=(464,119))
seq=[64+69*i for i in range(12)]
def row(y,label,items,bits=False):
    text(35,y+4,label,dim,9)
    for k,v in enumerate(items):
        col=('#E8EFF2' if not bits else sea if v else '#E3F2F1')
        x=74+32*k
        rect(x,y-1,29,17,col)
        text(x+14.5,y+4,v,'#FFFFFF' if bits and v else ink,9)
row(96,"index",range(12))
row(75,"high",[x//32 for x in seq])
row(54,"low",[x%32 for x in seq])
row(28,"t(high)",[t(x//32) for x in seq],True)
row(7,"t(low)",[t(x%32) for x in seq],True)
can.showPage();can.save()

from pathlib import Path
import csv
with Path('minima.csv').open(encoding='utf-8-sig') as f:
    rows={int(row['n']):int(row['minimum_odd_d']) for row in csv.DictReader(f)}
can=Canvas("minima-ratios.pdf",initialFontName="VeraBd",pagesize=(464,155))
x=lambda n:29+410*n/1264
y=lambda v:21+17*v
for v in (0,1,2,3,4,5,6):
    line(29,y(v),439,y(v),'#D5E2E6',.5)
    text(15,y(v)-3,v,dim,8)
for n in (4,200,400,600,800,1000,1264):
    text(x(n),7,n,dim,8)
for b,col in ((1,hot),(0,sea)):
    can.saveState()
    can.setFillAlpha(.83)
    for n in range(4+b,1265,2):
        circle(x(n),y(rows[n]/n**3),1.05,col)
    can.restoreState()
for n in (369,915,1075):
    a=x(n);b=y(rows[n]/n**3)
    circle(a,b,2.6,hot)
    text(a,b+7,str(n),ink,8)
text(50,142,'D(n) / n^3',ink,9)
circle(124,145,2.5,hot);text(142,142,'odd',hot,9)
circle(172,145,2.5,sea);text(191,142,'even',sea,9)
text(454,7,'n',ink,9,'VeraIt')
can.showPage();can.save()
