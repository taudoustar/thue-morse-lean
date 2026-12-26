"""Rebuild the neighboring minima figures. Requires the reportlab package."""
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


can=Canvas("neighbors-turns.pdf",initialFontName="VeraBd",pagesize=(464,75))
for j,Y in enumerate([[19,39,61],[19,61,35],[56,15,46],[61,39,19]]):
    x0=15+115*j
    rect(x0-6,3,99,69,'#F2F6F8')
    for i in range(2):
        line(x0+5+i*38,Y[i],x0+43+i*38,Y[i+1],sea if Y[i+1]>Y[i] else hot,2.5)
    for i,v in enumerate(Y):
        circle(x0+5+i*38,v,3.6,ink)
can.showPage();can.save()
can=Canvas("neighbors-window.pdf",initialFontName="VeraBd",pagesize=(464,125))
loc=lambda q:160+75*q
for i in range(-3,8,2):
    x=loc(i/2)
    line(x,18,x,111,'#D3DFE6',.7)
    text(x,5,(('+' if i>0 else '')+str(i/2)),dim,9)
line(loc(0),18,loc(0),111,ink,.85)
text(loc(0),5,"0",ink,9)
for j,(label,lo,hi,col) in enumerate([('n - 1',.5,3.5,sea),('n',-.5,.5,hot),('n + 1',-1.5,1.5,sea)]):
    y=98-j*32
    text(21,y-3,label,ink,9)
    line(loc(lo),y,loc(hi),y,col,4)
    circle(loc(lo),y,4,col);circle(loc(lo),y,2.5,'#FFFFFF')
    circle(loc(hi),y,4,col)
can.showPage();can.save()
can=Canvas("neighbors-local.pdf",initialFontName="VeraBd",pagesize=(464,138))
x=lambda q:41+393*(q*3-1)
y=lambda r:20+123*r
for v in (0,.125,.25,.375,.5,.625,.75):
    line(x(1/3),y(v),x(2/3),y(v),'#D4DFE5',.6)
    text(18,y(v)-3,str(v),dim,8)
for q,f in [(1/3,"1/3"),(.4,"0.4"),(.5,"1/2"),(.6,"0.6"),(2/3,"2/3")]:
    line(x(q),20,x(q),y(.75),'#D4DFE5',.5)
    text(x(q),6,f,dim,8)
for col,lab,j,fr in [(sea,'odd center',0,lambda v:1-3*v/4),(hot,'even center',1,lambda v:(3*v-1)/4),(ink,'average',2,lambda v:3/8)]:
    line(90+j*118,127,107+j*118,127,col,2)
    text(145+j*118,124,lab,col,9)
    if j==2:can.setDash(4,3)
    for a,b in ((1/3,.5),(.5,2/3)):
        line(x(a),y(fr(min(a,1-a))),x(b),y(fr(min(b,1-b))),col,1.9)
    can.setDash()
text(453,6,'q',ink,9,'VeraIt')
can.showPage();can.save()
