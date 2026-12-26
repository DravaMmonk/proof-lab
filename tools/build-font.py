"""Rebuild with Python, fonttools[woff], and Debian fonts-dejavu-core."""
from pathlib import Path
from os import environ
from port_glyphs import export_glyphs
from math import hypot, sin, cos, pi
from fontTools.fontBuilder import FontBuilder
from fontTools.otlLib.builder import buildMathTable
from fontTools.ttLib import TTFont
from fontTools.pens.ttGlyphPen import TTGlyphPen
from fontTools.pens.recordingPen import DecomposingRecordingPen
from fontTools.pens.transformPen import TransformPen

share=Path(environ.get('DEJAVU_SHARE','/usr/share'))
base=share/'fonts/truetype/dejavu'
out=Path('dist/assets/fonts')
notice=(share/'doc/fonts-dejavu-core/copyright').read_text().split('Files: *\n')[1].split('Files: debian/')[0]
notice='\n'.join(line.rstrip() for line in notice.splitlines())+'\n'
(out/'LICENSE.txt').write_text('QED Math 1.4 — modified from DejaVu Sans and DejaVu Sans Mono.\n'+notice)
chars=''.join(chr(i) for i in range(32,127))+''.join(chr(i) for i in range(913,970) if i!=930)
chars+='𝔹∶∼⁻⁺₋₊₀₁₂₃₄₅₆₇₈₉⁰¹²³⁴⁵⁶⁷⁸⁹ⁿₙᵢ′″∀∃∄∧∨¬→↔←↦⇒⇔⊢⊨⊥⊤⟨⟩≔∣∤∥≡≠≤≥≈±×÷−∓∗∘·⋅∈∉⊂⊃⊆⊇∅∪∩ℕℤℚℝℂ∑∏∫∞∂∇√∛∝≃≅…⋯⊕⊗⌊⌋⌈⌉'
# Include the same compact operators, script letters and indices on both
# platforms. Combining marks have zero advance, including in SVG labels.
chars+='⁄∕¼½¾éóöĜˢˣ̄̂ᵇᵏᵖᵣᵧᶜ–“”•⁽⁾ₐₑₒₓₕₖₗₘₚₛₜℓℙℱℳ⅓⅔↑↓↟↠↪∖∮≢⊔⊲⋆①│□◇○◎⧺ⱼ𝒪𝒫𝒰𝒵𝔽𝟘𝟙≪≫↝⊣∐⇐∴∵∋↗↘𝒦𝒜𝒞𝒮ⁱᵃ̿⋃'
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
def arc(x,y,rx,ry,start,end):
    angles=[(start+(end-start)*i/12)*pi/180 for i in range(13)]
    return [(x+rx*cos(a),y+ry*sin(a)) for a in angles]

# Match the rounded terminals, cap height and axis of the original operators.
paths.update({
    '↦':(790,[(92,114),(92,526)],[(92,320),(697,320)],[(497,523),(697,320),(497,117)]),
    '↪':(913,arc(147,440,110,120,90,-90),[(147,320),(825,320)],[(620,523),(825,320),(620,117)]),
    '↠':(937,[(80,320),(855,320)],[(457,523),(662,320),(457,117)],[(650,523),(855,320),(650,117)]),
    '⇒':(834,[(86,411),(622,411)],[(86,229),(622,229)],[(507,559),(747,320),(507,81)]),
    '⇔':(980,[(189,411),(791,411)],[(189,229),(791,229)],[(315,545),(90,320),(315,95)],[(665,545),(890,320),(665,95)]),
    '⊨':(680,[(98,24),(98,616)],[(98,421),(585,421)],[(98,219),(585,219)]),
    '∄':(625,*paths['∃'][1:],[(64,-3),(557,735)]),
    '≠':(592,*paths['='][1:],[(159,32),(433,608)]),
    '≡':(592,[(88,528),(504,528)],[(88,320),(504,320)],[(88,112),(504,112)]),
    '∈':(637,[(547,574),(345,574)],arc(345,320,250,254,90,270),[(345,66),(547,66)],[(95,320),(525,320)]),
    '<':(620,[(525,552),(89,320),(525,88)]),
    '>':(620,[(95,552),(531,320),(95,88)]),
    '≤':(620,[(525,632),(89,407),(525,182)],[(89,8),(525,8)]),
    '≥':(620,[(95,632),(531,407),(95,182)],[(95,8),(531,8)]),
    'ℕ':(736,[(91,44),(91,686),(458,44),(645,44),(645,686)],[(91,686),(278,686),(645,44)]),
    'ℤ':(664,[(84,686),(585,686),(266,44)],[(398,686),(79,44),(580,44)]),
    'ℚ':(758,arc(365,364,274,330,0,360),arc(365,364,134,330,90,270),[(405,218),(664,-66)]),
    'ℝ':(736,[(93,44),(93,686),(407,686)],[(236,44),(236,686)],arc(407,497,185,189,90,-90),[(407,308),(93,308)],[(403,308),(633,44)]),
    'ℂ':(692,arc(382,364,285,330,42,318),arc(382,364,142,330,90,270)),
    '𝔹':(704,[(92,44),(92,686),(396,686)],[(236,44),(236,686)],arc(396,530,177,156,90,-90),[(92,374),(409,374)],arc(409,209,197,165,90,-90),[(409,44),(92,44)]),
})
# Two bars must remain distinct even without OpenType mark stacking.
paths['̿']=(0,[(-405,676),(-48,676)],[(-405,834),(-48,834)])
paths['∉']=(637,*paths['∈'][1:],[(178,-30),(470,670)])

# Script capitals missing in DejaVu Sans. Keep the same 730-unit cap
# height as the number systems and a slight slant to distinguish O from 0.
paths.update({
    '𝒜':(756,[(66,45),(172,79),(558,679),(535,56),(678,77)],[(151,253),(582,253)]),
    '𝒞':(702,[(x+(y-360)*.18,y) for x,y in arc(350,360,246,318,47,321)],
          arc(479,552,127,112,25,-155)),
    '𝒮':(681,[(x+(y-360)*.20,y) for x,y in
           arc(338,517,209,157,8,270)+arc(338,201,227,159,90,-176)],
          [(561,543),(487,465)],[(83,178),(158,253)]),
    '𝒦':(765,[(87,562),(154,658),(282,658),(117,51)],[(202,325),(643,675)],[(318,409),(530,58),(620,54),(690,139)]),
    '𝒪':(721,[(x+(y-360)*.18,y) for x,y in arc(360,360,255,320,0,360)],
          arc(460,542,130,118,210,430)),
    '𝒫':(692,[(123,51),(286,660)],arc(348,484,265,191,158,-114),
          [(71,54),(235,54)]),
    '𝒰':(795,[(71,592),(143,670),(237,670),(146,225)],
          arc(318,225,172,175,180,360),[(490,225),(635,669),(506,117),(556,52),(692,147)]),
    '𝒵':(700,[(85,550),(164,655),(605,655),(90,54),(522,54),(615,152)],
          [(218,346),(495,346)]),
})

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
            radius=(43 if bold else 34) if c in 'ℕℤℚℝℂ𝔹̿' else (49 if bold else 39)
            for line in lines:
                for a,b in zip(line,line[1:]):stroke(pen,a,b,radius)
        else:
            mapping,g=fonts[int(c in 'Il0')]
            if c!='\0' and ord(c) not in mapping:raise ValueError('Missing glyph '+c)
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
    fb.setupNameTable(dict(familyName='QED Math',styleName=style,fullName='QED Math '+style,uniqueFontIdentifier='QED Math 1.4 '+style,psName='QEDMath-'+style,version='Version 1.4',copyright=sources[0]['name'].getDebugName(0),licenseDescription=notice))
    fb.setupOS2(sTypoAscender=940,sTypoDescender=-250,usWinAscent=1100,usWinDescent=340,usWeightClass=700 if bold else 500,sxHeight=547,sCapHeight=729,fsSelection=32 if bold else 0)
    fb.setupPost();fb.setupMaxp();fb.font['head'].macStyle=int(bold)
    # MathML fractions use QED's 320-unit axis and the weight of the minus
    # stroke. Keep scripts legible on the phone even inside a second fraction.
    buildMathTable(fb.font, constants=dict(
        ScriptPercentScaleDown=92, ScriptScriptPercentScaleDown=84,
        AxisHeight=320, FractionRuleThickness=88 if bold else 72,
        FractionNumeratorShiftUp=640, FractionDenominatorShiftDown=615,
        FractionNumeratorDisplayStyleShiftUp=690, FractionDenominatorDisplayStyleShiftDown=665,
        FractionNumeratorGapMin=104, FractionDenominatorGapMin=104,
        FractionNumDisplayStyleGapMin=128, FractionDenomDisplayStyleGapMin=128))
    fb.font['head'].fontRevision=1.4
    fb.font.recalcTimestamp=False
    fb.font['head'].created=fb.font['head'].modified=3800000000
    fb.font.flavor='woff2'
    dest=out/('QEDMath-'+style+'.woff2');fb.save(dest)
    print(style,len(cmap),dest.stat().st_size,'missing',set(chars)-set(map(chr,cmap)))

export_glyphs(out)
