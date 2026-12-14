import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 737176440 (.node 290990700 (.node 164324160 (.node 133024320 (.leaf 0) .empty) (.leaf 232792560)) (.node 362121760 (.leaf 318558240) (.leaf 439719280))) (.node 1474352880 (.node 1130706720 (.leaf 931170240) (.leaf 1263731040)) (.node 1540012320 (.leaf 1504198080) (.leaf 1551950400))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2394437760 (.node 2172730560 (.node 1920538620 (.leaf 1862340480) (.leaf 2069267200)) (.node 2300538240 (.leaf 2261413440) (.leaf 2366724360))) (.node 3103900800 (.node 2793510720 (.leaf 2586584000) (.leaf 2893278960)) (.node 3392120160 (.leaf 3259095840) (.leaf 3491888400))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1629547920 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4763293920 (.node 4190266080 (.node 3890961360 (.node 3776412640 (.leaf 3698815120) .empty) (.leaf 3996272280)) (.node 4436752320 (.leaf 4389802560) (.leaf 4733448720))) (.node 4888643760 (.node 4811046240 (.leaf 4799108160) (.leaf 4834922400)) (.node 5121436320 (.leaf 5034139110) (.leaf 5179634460))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6518191680 (.node 5625820200 (.node 5520509280 (.leaf 5431826400) (.leaf 5559634080)) (.node 6052606560 (.leaf 5845679840) (.leaf 6362996640))) (.node 6809182380 (.node 6663687030 (.leaf 6651216000) (.leaf 6750984240)) (.node 7057290240 (.leaf 7035508480) (.leaf 7150057200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5317472160 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3550086540 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8147739600 (.node 8058204000 (.node 7648898400 (.node 7552825280 (.leaf 7449361920) .empty) (.leaf 7695848160)) (.node 8094018240 (.leaf 8070142080) (.leaf 8129832480))) (.node 8779605120 (.node 8380532160 (.leaf 8293234950) (.leaf 8438730300)) (.node 9182373200 (.leaf 8884916040) (.leaf 9311702400))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10294604320 (.node 9922782870 (.node 9893683800 (.leaf 9832062240) (.leaf 9910311840)) (.node 10068278220 (.leaf 10010080080) (.leaf 10087677600))) (.node 10811921120 (.node 10514463960 (.leaf 10409153040) (.leaf 10708457760)) (.node 11329237920 (.leaf 10907994240) (.leaf 11353114080))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9777287520 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12144011880 (.node 11968276320 (.node 11639628000 (.node 11552330790 (.leaf 11406835440) .empty) (.leaf 11905676640)) (.node 12056204160 (.leaf 12038700960) (.leaf 12105213120))) (.node 13091158080 (.node 12570798240 (.leaf 12519066560) (.leaf 13036383360)) (.node 13346773440 (.leaf 13169407680) (.leaf 13501968480))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14683838400 (.node 14588333760 (.node 13967553600 (.leaf 13796022240) (.leaf 14167090080)) (.node 14648024160 (.leaf 14612209920) (.leaf 14665931280))) (.node 15227372160 (.node 14898723840 (.leaf 14743528800) (.leaf 15164772480)) (.node 15778162400 (.leaf 15364308960) (.leaf 15829894080))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13553700160 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11388928320 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7255368120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 33754921200 (.node 33263470240 (.node 32956775280 (.node 32746153440 (.leaf 16295479200) .empty) (.leaf 33056543520)) (.node 33483329880 (.leaf 33455616480) (.leaf 33677323680))) (.node 34298103840 (.node 33987713760 (.leaf 33929515620) (.leaf 34012218240)) (.node 34345856160 (.leaf 34310041920) (.leaf 34375701360))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 35500865400 (.node 34918884000 (.node 34562848320 (.leaf 34453298880) (.leaf 34586323200)) (.node 35384469120 (.leaf 35268072840) (.leaf 35487932480))) (.node 35694859200 (.node 35617261680 (.leaf 35559063540) (.leaf 35685730080)) (.node 35850054240 (.leaf 35717029920) (.leaf 36005249280))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 34381670400 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 37246809600 (.node 36897620760 (.node 36714712320 (.node 36522566080 (.leaf 36315639360) .empty) (.leaf 36781224480)) (.node 37043116110 (.leaf 37014017040) (.leaf 37188611460))) (.node 37640766240 (.node 37604952000 (.leaf 37557199680) (.leaf 37634797200)) (.node 37712394720 (.leaf 37676580480) (.leaf 37821944160))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 38953955040 (.node 38672664030 (.node 38527168680 (.leaf 38177979840) (.leaf 38643564960)) (.node 38818159380 (.leaf 38747028320) (.leaf 38843101440))) (.node 39264345120 (.node 39011132160 (.leaf 38976125760) (.leaf 39109150080)) (.node 39574735200 (.leaf 39474966960) (.leaf 39781661920))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 37845419040 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 36215871120 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 40816295520 (.node 40302211950 (.node 40156716600 (.node 40040320320 (.leaf 39973808160) .empty) (.leaf 40273112880)) (.node 40472649360 (.leaf 40447707300) (.leaf 40750950240))) (.node 40971490560 (.node 40899862080 (.leaf 40893893040) (.leaf 40935676320)) (.node 41786264520 (.leaf 41592270720) (.leaf 41902660800))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 42833831040 (.node 42102197280 (.node 42077255220 (.leaf 42006124160) (.leaf 42094372320)) (.node 42368245920 (.leaf 42213050880) (.leaf 42523440960))) (.node 43232904000 (.node 43118355280 (.leaf 43040757760) (.leaf 43217254080)) (.node 43415812440 (.leaf 43299416160) (.leaf 43532208720))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 41931759870 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 45045360360 (.node 44194772160 (.node 44152988880 (.leaf 43731745200) (.leaf 44158957920)) (.node 44747903200 (.leaf 44230586400) (.leaf 44851366560))) (.node 45361293120 (.node 45265220000 (.leaf 45161756640) (.leaf 45353468160)) (.node 45782536800 (.leaf 45749864160) (.leaf 46092926880))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 47453868000 (.node 46674908280 (.node 46491999840 (.leaf 46455048640) (.leaf 46558512000)) (.node 46990841040 (.leaf 46791304560) (.leaf 47412084720))) (.node 47988523440 (.node 47525496480 (.leaf 47489682240) (.leaf 47567279760)) (.node 48188059920 (.leaf 48110462400) (.leaf 48304456200))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 46377451120 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 43561307790 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 39958158240 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15985089120 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 49714144480 (.node 49041632640 (.node 48620388960 (.node 48524315840 (.leaf 48487364640) .empty) (.leaf 48886437600)) (.node 49618071360 (.leaf 49196827680) (.leaf 49625896320))) (.node 50050400400 (.node 49817607840 (.leaf 49751095680) (.leaf 49934004120)) (.node 50231461280 (.leaf 50127997920) (.leaf 50748778080))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 52145533440 (.node 51563552040 (.node 51247619280 (.leaf 50826375600) (.leaf 51447155760)) (.node 51746460480 (.leaf 51679948320) (.leaf 51861009200))) (.node 52766313600 (.node 52488596160 (.leaf 52455923520) (.leaf 52611118560)) (.node 52884992160 (.leaf 52877167200) (.leaf 52973240320))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 50784592320 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 54228414240 (.node 54007873920 (.node 53387093760 (.node 53193099960 (.leaf 53076703680) .empty) (.leaf 53490557120)) (.node 54079502400 (.leaf 54043688160) (.leaf 54085471440))) (.node 54706251600 (.node 54531657180 (.leaf 54506715120) (.leaf 54677152530)) (.node 54939044160 (.leaf 54822647880) (.leaf 55005556320))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 56161205100 (.node 55870214400 (.node 55404629280 (.leaf 55197702560) (.leaf 55715019360)) (.node 56025409440 (.leaf 56003238720) (.leaf 56136263040))) (.node 56452195800 (.node 56306700450 (.leaf 56232336160) (.leaf 56335799520)) (.node 57133945440 (.leaf 56646189600) (.leaf 57157420320))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 55021206240 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 53047604610 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 57965347440 (.node 57422164800 (.node 57344567280 (.node 57338598240 (.leaf 57302784000) .empty) (.leaf 57374412480)) (.node 57790753020 (.leaf 57765810960) (.leaf 57936248370))) (.node 58280302080 (.node 58198140000 (.leaf 58081743720) (.leaf 58264652160)) (.node 58663725120 (.leaf 58456798400) (.leaf 58763493360))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 59565796290 (.node 59284505280 (.node 59227328160 (.leaf 59129310240) (.leaf 59262334560)) (.node 59420300940 (.leaf 59362102800) (.leaf 59491432000))) (.node 60393041280 (.node 59711291640 (.leaf 59594895360) (.leaf 60060480480)) (.node 60526065600 (.leaf 60416516160) (.leaf 60597694080))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 58974115200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 61340839560 (.node 61049848860 (.node 60967146240 (.node 60681260640 (.leaf 60633508320) .empty) (.leaf 60991650720)) (.node 61224443280 (.leaf 61108047000) (.leaf 61302040800))) (.node 61922820960 (.node 61523748000 (.leaf 61457235840) (.leaf 61715894240)) (.node 62233211040 (.leaf 62022589200) (.leaf 62388406080))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 63652137120 (.node 62750527840 (.node 62621198640 (.leaf 62552730240) (.leaf 62679396780)) (.node 63125582520 (.leaf 62853991200) (.leaf 63319576320))) (.node 63892604160 (.node 63856789920 (.leaf 63785161440) (.leaf 63862758960)) (.node 63940356480 (.leaf 63928418400) (.leaf 64250746560))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 62521430400 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 60603663120 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 57266969760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 65492306880 (.node 64782843840 (.node 64688944320 (.node 64561136640 (.leaf 64457673280) .empty) (.leaf 64755130440)) (.node 65181916800 (.leaf 64974990080) (.leaf 65281685040))) (.node 65880294480 (.node 65780526240 (.leaf 65647501920) (.leaf 65811826080)) (.node 65966060160 (.leaf 65938492620) (.leaf 66087221200))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 67199452320 (.node 66911232960 (.node 66578672160 (.leaf 66384678360) (.leaf 66778208640)) (.node 67151700000 (.leaf 67121854800) (.leaf 67187514240))) (.node 67568040540 (.node 67277049840 (.leaf 67223328480) (.leaf 67509842400)) (.node 67716769120 (.leaf 67705878240) (.leaf 67820232480))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 66279367440 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 69052093110 (.node 68441012640 (.node 68041939680 (.node 68014226280 (.leaf 67948040160) .empty) (.leaf 68234085920)) (.node 68906597760 (.leaf 68751402720) (.leaf 69039622080))) (.node 69538463280 (.node 69197588460 (.leaf 69139390320) (.leaf 69423914560)) (.node 69837768000 (.leaf 69643774200) (.leaf 70037304480))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 70827136380 (.node 70482424320 (.node 70446610080 (.leaf 70380950640) (.leaf 70458548160)) (.node 70681641030 (.leaf 70536145680) (.leaf 70768938240))) (.node 71570779280 (.node 71273322120 (.leaf 71168011200) (.leaf 71493181760)) (.node 72165693600 (.leaf 71700108480) (.leaf 72220468320))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 70084254240 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 67908915360 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 73200327200 (.node 72704792160 (.node 72456684300 (.node 72398486160 (.leaf 72311188950) .empty) (.leaf 72683010400)) (.node 72902870040 (.leaf 72797559120) (.leaf 73096863840))) (.node 73717644000 (.node 73343350080 (.leaf 73296400320) (.leaf 73705705920)) (.node 73777334400 (.leaf 73741520160) (.leaf 73795241520))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 74532417960 (.node 74294082720 (.node 74028034080 (.leaf 73940736870) (.leaf 74086232220)) (.node 74444610240 (.leaf 74427107040) (.leaf 74493619200))) (.node 75424789440 (.node 74907472640 (.leaf 74829875120) (.leaf 74959204320)) (.node 75557813760 (.leaf 75479564160) (.leaf 75570284790))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 73911637800 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 76976739840 (.node 76056654960 (.node 75890374560 (.leaf 75735179520) (.leaf 75942106240)) (.node 76355959680 (.leaf 76161965880) (.leaf 76555496160))) (.node 77072244480 (.node 77036430240 (.leaf 77000616000) (.leaf 77054337360)) (.node 77287129920 (.leaf 77131934880) (.leaf 77553178560))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 79201202080 (.node 78373495200 (.node 78166568480 (.leaf 77752715040) (.leaf 78218300160)) (.node 78994275360 (.leaf 78683885280) (.leaf 79149470400))) (.node 79814592000 (.node 79615055520 (.leaf 79443524160) (.leaf 79751992320)) (.node 80295526080 (.leaf 80235835680) (.leaf 80313433200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 77615778240 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 75657582000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 72298717920 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 64308944700 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 48420852480 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 55 134 30030240240) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (134 * (maximumGapScale / 10) : ℕ) 14665931280 =
      [0, 0, 30030240240, 32590958400, 33289336080, 33289336080, 43066623600, 43066623600, 59362102800, 59362102800, 62853991200, 62853991200, 69372182880, 69372182880, 82175773680, 82175773680, 82408566240, 82408566240, 101963141280, 101963141280, 111507636240] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 134 14665931280 = 30030240240 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 55 134 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 55 134 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 55 134 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 55 134 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 55 134 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 55 134 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 55 134 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 55 134 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 55 134 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 55 134 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 55 134 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 55 134 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 55 134 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 55 134 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 55 134 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 55 134 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 55 134 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 55 134 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 55 134 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 55 134 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 55 134 20 phases = true := by
  decide +kernel

theorem exactSample_55_134 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((134 : ℕ) : ℝ)/10) =
      ((30030240240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 55 134 (by decide) 30030240240 14665931280 phases ?_ phasesBound witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
