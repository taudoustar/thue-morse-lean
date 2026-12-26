"""Rebuild the three vector figures. Requires the reportlab package."""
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
can=Canvas("cubic-wave.pdf",initialFontName="VeraBd",pagesize=(464,112))
xx=lambda t: 48+374*t
yy=lambda t: 23+385*(t-2.8)
for j in [2.8,2.9,3.0]:
    line(45,yy(j),429,yy(j))
    text(26,yy(j)-3,f'{j:.1f}',dim,9)
for j,v in [(0,'1'),(.2,'1.2'),(.4,'1.4'),(.6,'1.6'),(.8,'1.8'),(1,'2')]:
    text(xx(j),7,v,dim,9)
    line(xx(j),21,xx(j),25)
for i in range(200):
    u=1+i/200
    v=u+.005
    line(xx(u-1),yy(u+2/u),xx(v-1),yy(v+2/v),sea,2)
circle(xx(sqrt(2)-1),yy(2*sqrt(2)),3,hot)
text(220,67,"z + 2/z",ink,11)
text(440,7,"z",ink,10,"VeraIt")
can.showPage()
can.save()
can=Canvas("cubic-carry.pdf",initialFontName="VeraBd",pagesize=(464,89))
for r in [0,1]:
    z=1+r
    n=8*z-2
    for i,w in enumerate([n,n+3]):
        x=96+211*i
        y=49-33*r
        text(x-57,y-3,w,dim,10)
        for l,c in enumerate(f"{w:05b}"):
            col=sea if l<2 else "#DCE9ED"
            rect(x-40+l*18,y-8,16,19,col)
            text(x-32+l*18,y-3,c,"#FFFFFF" if l<2 else ink,11,'VeraBd')
        text(x+74,y-3,"t = "+str(w.bit_count()%2),ink)
    line(184,y,236,y,dim)
    line(232,y+3,236,y,dim);line(232,y-3,236,y,dim)
    text(210,y+4,"+3",dim,9)
    text(436,y-3,"XOR  "+str((n.bit_count()^(n+3).bit_count())%2),hot)
for x in [96,307]:
    text(x-24,74,"high",sea,9)
    text(x+22,74,"low",dim,9)
can.showPage()
can.save()
can=Canvas("cubic-block.pdf",initialFontName="VeraBd",pagesize=(464,103))
Q,m=128,11
r=3
p,h=divmod(Q,m)
c=p+int(r<h)
y=55
x=lambda q: 106+q*2.20
rect(x(0),y-18,x(Q)-x(0),36,pale)
for j in range(-3,c+2):
    b=r+m*j
    a=x(b)
    text(a,y-12,b,ink if 0<=b<Q else hot,8.5)
    circle(a,y+4,3.1,sea if 0<=b<Q else hot)
line(x(0),y-22,x(0),y+22,sea,.8)
line(x(Q),y-22,x(Q),y+22,sea,.8)
text(x(0),y-34,0,sea)
text(x(Q),y-34,Q,sea)
text(52,85,'j < 0',hot)
text(245,85,'0 <= j < Q',sea)
text(425,85,'j >= Q',hot)
text(234,7,"Q = 128        m = 11        r = 3        c = 12",dim,10)
can.showPage()
can.save()
