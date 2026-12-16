"""Rebuild with Python, fonttools[woff], and Debian fonts-dejavu-core."""
from pathlib import Path
from port_glyphs import export_glyphs
from math import hypot
from fontTools.fontBuilder import FontBuilder
from fontTools.ttLib import TTFont
from fontTools.pens.ttGlyphPen import TTGlyphPen
from fontTools.pens.recordingPen import DecomposingRecordingPen
from fontTools.pens.transformPen import TransformPen

base=Path('/usr/share/fonts/truetype/dejavu')
out=Path('dist/assets/fonts')
notice=Path('/usr/share/doc/fonts-dejavu-core/copyright').read_text().split('Files: *\n')[1].split('Files: debian/')[0]
notice='\n'.join(line.rstrip() for line in notice.splitlines())+'\n'
(out/'LICENSE.txt').write_text('QED Math 1.0 — modified from DejaVu Sans and DejaVu Sans Mono.\n'+notice)
chars=''.join(chr(i) for i in range(32,127))+''.join(chr(i) for i in range(913,970) if i!=930)
chars+='∶∼⁻⁺₋₊₀₁₂₃₄₅₆₇₈₉⁰¹²³⁴⁵⁶⁷⁸⁹ⁿₙᵢ′″∀∃∄∧∨¬→↔←↦⇒⇔⊢⊨⊥⊤⟨⟩≔∣∤∥≡≠≤≥≈±×÷−∓∗∘·⋅∈∉⊂⊃⊆⊇∅∪∩ℕℤℚℝℂ∑∏∫∞∂∇√∛∝≃≅…⋯⊕⊗⌊⌋⌈⌉'
# Coordinates on a 1000 unit grid. Logic and arithmetic share the 320 axis.
paths={
'→':(764,[(88,320),(673,320)],[(468,523),(673,320),(468,117)]),
'←':(764,[(676,320),(91,320)],[(296,523),(91,320),(296,117)]),
'↔':(900,[(88,320),(812,320)],[(275,512),(88,320),(275,128)],[(625,512),(812,320),(625,128)]),
'∨':(702,[(82,519),(351,121),(620,519)]),
'∧':(702,[(82,121),(351,519),(620,121)]),
'⊢':(646,[(102,24),(102,616)],[(102,320),(558,320)]),
'⊤':(620,[(82,597),(538,597)],[(310,597),(310,43)]),
'⊥':(620,[(82,43),(538,43)],[(310,597),(310,43)]),
'¬':(612,[(86,431),(521,431),(521,209)]),
'=':(592,[(88,422),(504,422)],[(88,218),(504,218)]),
'+':(594,[(83,320),(511,320)],[(297,106),(297,534)]),
'−':(594,[(83,320),(511,320)]),
'×':(590,[(124,491),(466,149)],[(466,491),(124,149)]),
'∀':(645,[(75,694),(322,46),(570,694)],[(177,419),(467,419)]),
'∃':(563,[(85,690),(465,690),(465,48),(85,48)],[(122,366),(465,366)]),
}
def stroke(p,a,b,r):
    x,y=a;u,v=b
    h=hypot(u-x,v-y);dx=(u-x)*r/h;dy=(v-y)*r/h
    p.moveTo((x-dy,y+dx));p.lineTo((u-dy,v+dx))
    p.qCurveTo((u+dx-dy,v+dy+dx),(u+dx,v+dy))
    p.qCurveTo((u+dx+dy,v+dy-dx),(u+dy,v-dx))
    p.lineTo((x+dy,y-dx));p.qCurveTo((x-dx+dy,y-dy-dx),(x-dx,y-dy))
    p.qCurveTo((x-dx-dy,y-dy+dx),(x-dy,y+dx));p.closePath()
for bold in [False,True]:
    suffix=('-Bold' if bold else '')+'.ttf'
    sources=[TTFont(base/('DejaVuSans'+s+suffix)) for s in ('','Mono')]
    fonts=[(f.getBestCmap(),f.getGlyphSet()) for f in sources]
    cmap={};glyphs={};metrics={}
    for c in dict.fromkeys('\0'+chars):
        name='.notdef' if c=='\0' else 'uni%04X'%ord(c)
        pen=TTGlyphPen(None)
        if c in paths:
            w,*lines=paths[c]
            for line in lines:
                for a,b in zip(line,line[1:]):stroke(pen,a,b,49 if bold else 39)
        else:
            mapping,g=fonts[int(c in 'Il0')]
            if c!='\0' and ord(c) not in mapping:continue
            key=mapping.get(ord(c),'.notdef')
            rec=DecomposingRecordingPen(g);g[key].draw(rec)
            sx=.77 if bold else .84
            sy=1
            if c in 'Iil':sx=.68 if c!='i' else .96
            if c=='0':sx=.86
            if c in '()[]':sx=.76
            if c in '₀₁₂₃₄₅₆₇₈₉⁰¹²³⁴⁵⁶⁷⁸⁹':sx=.91;sy=1.08
            w=round(g[key].width*sx/2.048)
            if c in '0123456789':w=526
            if c==' ':w=195
            rec.replay(TransformPen(pen,(sx/2.048,0,0,sy/2.048,(w-g[key].width*sx/2.048)/2,0)))
        gl=pen.glyph()
        if c in paths:gl.flags[0]|=64
        gl.recalcBounds(None)
        glyphs[name]=gl;metrics[name]=(w,gl.xMin)
        if c!='\0':cmap[ord(c)]=name
    fb=FontBuilder(1000,isTTF=True)
    fb.setupGlyphOrder(list(glyphs));fb.setupCharacterMap(cmap);fb.setupGlyf(glyphs);fb.setupHorizontalMetrics(metrics)
    fb.setupHorizontalHeader(ascent=940,descent=-250)
    style='Bold' if bold else 'Medium'
    fb.setupNameTable(dict(familyName='QED Math',styleName=style,fullName='QED Math '+style,uniqueFontIdentifier='QED Math 1.0 '+style,psName='QEDMath-'+style,version='Version 1.0',copyright=sources[0]['name'].getDebugName(0),licenseDescription=notice))
    fb.setupOS2(sTypoAscender=940,sTypoDescender=-250,usWinAscent=1100,usWinDescent=340,usWeightClass=700 if bold else 500,sxHeight=547,sCapHeight=729,fsSelection=32 if bold else 0)
    fb.setupPost();fb.setupMaxp();fb.font['head'].macStyle=int(bold)
    fb.font.flavor='woff2'
    dest=out/('QEDMath-'+style+'.woff2');fb.save(dest)
    print(style,len(cmap),dest.stat().st_size,'missing',set(chars)-set(map(chr,cmap)))

export_glyphs(out)
