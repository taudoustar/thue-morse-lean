"""Rebuild the three peak figures. Requires the reportlab package."""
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
from tm_direct import exact
from check_peaks import forms_of

can=Canvas("peak-sample.pdf",initialFontName="VeraBd",pagesize=(464,153))
xx=lambda y:34+(y-100)*406/650
yy=lambda z:21+z*1.24
for j in range(0,91,30):
    line(34,yy(j),441,yy(j))
    text(18,yy(j)-3,j,dim,9)
for j in [100,200,300,400,500,600,700]:
    text(xx(j),6,j,dim,9)
for m,col in [(3,hot),(5,sea)]:
    line(xx(106),yy(106/m**2+5),xx(750),yy(750/m**2+5),col,1)
for d in range(101,751,2):
    if forms_of(d,1):continue
    a,_=exact(d)
    x=xx(d)
    y=yy(a)
    if forms_of(d,3):
        circle(x,y,2.55,hot)
    elif forms_of(d,5):
        circle(x,y,2.55,sea)
    elif d in (105,417):
        circle(x,y,2.75,ink)
    else: circle(x,y,1.14,'#8A9FAE')
    if d in (105,417):
        text(x+10,y+6,d,ink,8)
    if d in (189,387):
        text(x,y+7,d,hot,8)
text(xx(583),yy(80),'d / 9 + 5',hot,10)
text(xx(655),yy(39),'d / 25 + 5',sea,10)
text(42,141,'A(d)',ink,9)
text(450,16,'d',ink,9,'VeraIt')
can.showPage();can.save()
can=Canvas("peak-high.pdf",initialFontName="VeraBd",pagesize=(464,86))
for h in range(16):
    def color(j):return j.bit_count()%2
    a,b=color(h)^color(h+1),color(h+1)^color(h+2)
    x=72+24*h
    bg=hot if a and b else pale
    fg='#ffffff' if a and b else ink
    text(x,72,h,dim,8)
    rect(x-11,44,22,21,bg)
    text(x,51,f'{a}{b}',fg,9)
    if a and b:
        text(x,32,h+1,hot,9)
for h,v in [(2,1),(3,7),(10,1)]:
    x=72+h*24
    end=x+24*v
    line(x,18,end,18,hot,1.2)
    circle(x,18,2,hot);circle(end,18,2,hot)
    text((x+end)/2,4,v,hot,9)
text(37,72,'h',dim,9,'VeraIt')
text(37,51,'pair',dim,9)
text(37,32,'K',dim,9,'VeraIt')
text(37,9,'gap',dim,9)
can.showPage();can.save()
can=Canvas("peak-finite.pdf",initialFontName="VeraBd",pagesize=(464,106))
xs=[30+i*44 for i in range(10)]
pop=[30,36,42,48,60,82,97,112,120,120]
ok=[7,7,13,9,8,15,15,22,30,30]
for i,x in enumerate(xs):
    top=18+pop[i]*.60
    u=18+ok[i]*.60
    rect(x-13,18,26,top-18,'#C9E5E3')
    rect(x-13,18,26,u-18,sea)
    text(x,top+3,pop[i],ink,8)
    text(x,5,i+1,dim,9)
    if ok[i]>13:text(x,19.5,ok[i],'#FFFFFF',8)
    else:text(x,u+2,ok[i],sea,8)
text(450,5,'k',dim,9,'VeraIt')
can.showPage();can.save()
