"""Join the nine PDF notes. First compile reading-guide.tex twice. Requires pypdf 6."""
from pathlib import Path
from pypdf import PdfReader,PdfWriter
from pypdf.annotations import Link
from hashlib import sha256
root=Path(__file__).resolve().parent
chapters=[
    ('minima',3,11,'最小奇公差的有限核验',[(7,'最后一个公差的上界'),(9,'精确值与预测')]),
    ('spikes',14,22,'三个相邻长度，中间能高出多少？',[(11,'九个余数与两侧长度'),(14,'加强下界的证明')]),
    ('heights',36,17,'一个最小公差能比两边大多少倍？',[(9,'平均值的分界'),(13,'有限例子'),(14,'十六倍处的分界')]),
    ('neighbors',53,13,'下一个最小公差会升还是降？',[(9,'连续升降'),(11,'相邻比值')]),
    ('critical',66,31,'一个通常给出精确最小值的公式',[(2,'极限分布'),(3,'两步长引理'),(27,'最小值公式的证明')]),
    ('cubic',97,24,'最小奇公差通常有多大？',[(16,'端部判据'),(22,'奇数目标构造')]),
    ('uniform',121,22,'每个长度都能用多大的公差实现？',[(9,'投影引理'),(20,'乘数选择')]),
    ('peaks',143,14,'最长同色等差数列从哪里开始？',[(3,'二幂附近的全部起点'),(14,'有限聚点')]),
    ('counts',157,13,'固定最长长度，能有多少奇公差？',[(2,'精确计数表'),(13,'长度十八的形状')])]
writer=PdfWriter()
writer.add_metadata({'/Title':'Thue–Morse 数列的最小奇公差、尖峰与计数','/Author':'OpenAI Codex',
                     '/Subject':'组合数论 · 九篇研究证明稿'})
writer.append(root/'reading-guide.pdf',import_outline=False)
writer.add_outline_item('阅读索引',1)
def phash(page):
    return sha256(page.get_contents().get_data()).digest()
content=[]
url_count=0
for i,(key,start,count,title,items) in enumerate(chapters,1):
    book=PdfReader(root/f'tm-{key}.pdf')
    if len(book.pages)!=count or len(writer.pages)!=start-1:raise ValueError(key)
    for page in book.pages:
        content.append(phash(page))
        url_count+=sum('/URI' in an.get_object().get('/A',{}) for an in page.get('/Annots',[]))
    writer.append(book,import_outline=False)
    bookmark=writer.add_outline_item(f'{i:02d}   '+title,start-1,is_open=False)
    for p,t in items:
        writer.add_outline_item(t,start+p-2,parent=bookmark)
    center=841.89-(208.263+(i-1)*29.81615)
    link=writer.add_annotation(page_number=1,annotation=Link(rect=(65,center-13,531,center+13),target_page_index=start-1))
    link["/Dest"][0]=writer.pages[start-1].indirect_reference
writer.page_mode='/UseOutlines'
dest=root/'tm-research.pdf'
writer.write(dest)
result=PdfReader(dest)
assert len(result.pages)==169
assert [phash(p) for p in result.pages[2:]]==content
assert sum('/URI' in an.get_object().get('/A',{}) for p in result.pages[2:]
           for an in p.get('/Annots',[]))==url_count
dests=[p.indirect_reference.idnum for p in result.pages]
assert [dests.index(a.get_object()['/Dest'][0].idnum)+1 for a in result.pages[1]['/Annots']]==[r[1] for r in chapters]
assert [result.get_destination_page_number(b)+1 for b in result.outline if not isinstance(b,list)]==[2]+[r[1] for r in chapters]
print('PASS',len(result.pages),'pages, 9 links,',len(content),'verified content streams,',url_count,'preserved references')
