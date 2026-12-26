"""Plot the two distribution functions. Requires reportlab."""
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

from math import log
def F(z):
    if z<=1: return z/(2*log(2))
    if z<=2: return (log(z)+1-z/2)/log(2)
    return 1.
can=Canvas("critical-dist.pdf",initialFontName="VeraBd",pagesize=(464,156))
x=lambda c: 37+102*c
y=lambda p: 20+112*p
for c in (0,.5,1,1.5,2,2.5,3,3.5,4):
    line(x(c),y(0),x(c),y(1),'#D6E0E6',.55)
    text(x(c),7,c,dim,8)
for p in (0,.25,.5,.75,1):
    line(x(0),y(p),x(4),y(p),'#D6E0E6',.55)
    text(17,y(p)-3,int(100*p).__str__()+'%',dim,8)
for ell,col,label in [(3,sea,'even'),(1,hot,'odd')]:
    z=(log(2)/ell)**2
    can.setDash(2.1,2.1)
    line(x(z),y(0),x(z),y(.5),col,1)
    can.setDash()
    path=can.beginPath()
    path.moveTo(x(0),y(0))
    for j in range(1,451):
        c=4*(j/450)**2
        path.lineTo(x(c),y(F(ell*sqrt(c))))
    can.setStrokeColor(HexColor(col));can.setLineWidth(1.9)
    can.drawPath(path)
    circle(x(z),y(.5),2.8,col)
    q=2.82 if ell==3 else 3.46
    line(x(q),144,x(q)+12,144,col,2)
    text(x(q)+34,141,label,col,9)
text(108,141,'P ( minimum / n^3 <= c )',ink,9)
text(x(4)+12,7,'c',ink,8,'VeraIt')
can.showPage()
can.save()
