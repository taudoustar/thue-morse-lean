"""Rebuild the peak-frequency plot. Requires the reportlab package."""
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

can=Canvas("height-phases.pdf",initialFontName="VeraBd",pagesize=(464,169))
x=lambda q:30+382*(4*q-1)
y=lambda v:23+384*v
for v in (0,1/16,1/8,3/16,1/4,5/16):
    line(30,y(v),412,y(v),'#D5E2E6',.5)
    from fractions import Fraction
    text(14,y(v)-2.5,str(Fraction(v)),dim,7)
for v,label in [(1/4,"1/4"),(1/3,"1/3"),(2/5,"2/5"),(1/2,"1/2")]:
    line(x(v),23,x(v),154,'#D5E2E6',.45)
    text(x(v),9,label,dim,8)
def vals(q):
    b=max(0,2.5*q-1)
    a=3/8-q/2+b/2
    return min(q,(1-q)/2),(1-q+min(q,1-2*q)+2*b)/4,a,a/2,1/16,1/32
for j,c in enumerate([sea,hot,'#4752A3','#A47413',ink,dim]):
    q0=1/4
    for q in (1/3,2/5,1/2):
        line(x(q0),y(vals(q0)[j]),x(q),y(vals(q)[j]),c,1.7 if j<4 else 1.2)
        q0=q
    a=[.30,.25,.21,.125,.0625,.03125][j]
    line(412,y(vals(.5)[j]),424,y(a),c,.65)
    text(441,y(a)-3,"u = "+str(2**(j+1)),c,8)
text(205,8,'q',ink,9,'VeraIt')
can.showPage();can.save()
