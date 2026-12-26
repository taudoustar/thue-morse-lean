"""Rebuild the arc figure. Requires the reportlab package."""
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
can=Canvas("every-arcs.pdf",initialFontName="VeraBd",pagesize=(464,100))
for i,Z in enumerate((.62,.86,.98)):
    y=84-30*i
    text(37,y-3,'Z = '+str(Z),dim,9)
    for j in range(5):
        x=84+72*j
        rect(x,y-3,72,6,'#F5DFD3')
        rect(x,y-3,72*Z,6,sea)
        circle(x,y,3.6,ink)
for i in range(6):
    text(84+72*i,5,['0','1/5','2/5','3/5','4/5','1'][i],dim,8)
can.showPage();can.save()
