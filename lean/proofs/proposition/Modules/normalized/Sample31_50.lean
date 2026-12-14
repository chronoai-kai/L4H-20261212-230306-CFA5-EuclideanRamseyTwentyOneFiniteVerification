import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 517316800 (.node 290990700 (.node 193993800 (.node 155195040 (.leaf 0) .empty) (.leaf 258658400)) (.node 387987600 (.leaf 332560800) (.leaf 465585120))) (.node 872972100 (.node 665121600 (.leaf 634888800) (.leaf 775975200)) (.node 931170240 (.leaf 895356000) (.leaf 969969000))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1662804000 (.node 1396755360 (.node 1163962800 (.node 1034633600 (.leaf 1018467450) .empty) (.leaf 1269777600)) (.node 1551950400 (.leaf 1496523600) (.leaf 1643241600))) (.node 1810608800 (.node 1745944200 (.leaf 1707145440) (.leaf 1780178400)) (.node 1862340480 (.leaf 1829084400) (.leaf 1904666400))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 997682400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2539555200 (.node 2450448000 (.node 2148854400 (.node 2095133040 (.leaf 1995364800) .empty) (.leaf 2327925600)) (.node 2483120640 (.leaf 2473420950) (.leaf 2521919400))) (.node 2940537600 (.node 2618916300 (.leaf 2586584000) (.leaf 2660486400)) (.node 2993047200 (.leaf 2974571600) (.leaf 3026303280))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3414290880 (.node 3259095840 (.node 3200897700 (.node 3174444000 (.leaf 3103900800) .empty) (.leaf 3223281600)) (.node 3325608000 (.leaf 3297894600) (.leaf 3362559200))) (.node 3834230400 (.node 3724680960 (.leaf 3597703200) (.leaf 3750546800)) (.node 3971167200 (.leaf 3879876000) (.leaf 4073869800))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3044210400 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1969783200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4526522000 (.node 4297708800 (.node 4190266080 (.node 4157010000 (.leaf 4138534400) .empty) (.leaf 4232592000)) (.node 4423058640 (.leaf 4323290400) (.leaf 4489570800))) (.node 4867480800 (.node 4801346550 (.leaf 4655851200) (.leaf 4849845000)) (.node 4966241280 (.leaf 4914509600) (.leaf 5121436320))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5742216480 (.node 5528823300 (.node 5431826400 (.node 5372136000 (.leaf 5354228880) .empty) (.leaf 5502369600)) (.node 5653533600 (.leaf 5587021440) (.leaf 5690484800))) (.node 6052606560 (.node 5986094400 (.leaf 5888282400) (.leaf 6025219200)) (.node 6137258400 (.leaf 6110804700) (.leaf 6207801600))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5320972800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6817496400 (.node 6466460000 (.node 6401795400 (.node 6285399120 (.leaf 6256300050) .empty) (.leaf 6446563200)) (.node 6651216000 (.leaf 6518191680) (.leaf 6738732000))) (.node 7242435200 (.node 7150057200 (.leaf 6983776800) (.leaf 7195406400)) (.node 7449361920 (.leaf 7294166880) (.leaf 7501093600))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7981459200 (.node 7711253550 (.node 7682154480 (.node 7648898400 (.leaf 7565758200) .empty) (.leaf 7700061600)) (.node 7830295200 (.leaf 7759752000) (.leaf 7856748900))) (.node 8225337120 (.node 8079271200 (.leaf 8018410400) (.leaf 8216208000)) (.node 8314020000 (.leaf 8277068800) (.leaf 8438730300))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7520990400 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6248642400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4118637600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 9053044000 (.node 8774488800 (.node 8613324720 (.node 8595417600 (.leaf 8535727200) .empty) (.leaf 8646580800)) (.node 8962513560 (.leaf 8846117280) (.leaf 9001312320))) (.node 9644263200 (.node 9311702400 (.leaf 9100072800) (.leaf 9477982800)) (.node 9734961600 (.leaf 9669844800) (.leaf 9777287520))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 10270260000 (.node 10087677600 (.node 10039179150 (.node 9893683800 (.leaf 9848916000) .empty) (.leaf 10046836800)) (.node 10158220800 (.leaf 10133323200) (.leaf 10242872640))) (.node 10604994400 (.node 10536926400 (.leaf 10309384800) (.leaf 10553262720)) (.node 10669659000 (.leaf 10641945600) (.leaf 10708457760))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 9829019200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 11329237920 (.node 10974506400 (.node 10923343200 (.node 10863652800 (.leaf 10793109600) .empty) (.leaf 10941250320)) (.node 11174042880 (.leaf 10992982000) (.leaf 11307067200))) (.node 11494132650 (.node 11427998400 (.leaf 11380969600) (.leaf 11445634200)) (.node 11768957200 (.leaf 11639628000) (.leaf 11805908400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 12324312000 (.node 12138469200 (.node 12062887200 (.node 11997770400 (.leaf 11972188800) .empty) (.leaf 12105213120)) (.node 12221609400 (.leaf 12156944800) (.leaf 12304749600))) (.node 12570798240 (.node 12461248800 (.leaf 12415603200) (.leaf 12544932400)) (.node 12803590800 (.leaf 12697776000) (.leaf 12932920000))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 11872420560 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 10766655900 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 13501968480 (.node 13191578400 (.node 13072197600 (.node 13036383360 (.leaf 12997584600) .empty) (.leaf 13094581500)) (.node 13269175920 (.leaf 13251268800) (.leaf 13302432000))) (.node 13755924000 (.node 13676562900 (.leaf 13634992800) (.leaf 13708895200)) (.node 13812358560 (.leaf 13773559800) (.leaf 13822058250))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 14433138720 (.node 14335120800 (.node 14200346160 (.node 14146624800 (.leaf 13967553600) .empty) (.leaf 14325696000)) (.node 14378364000 (.leaf 14355541200) (.leaf 14390812800))) (.node 14549535000 (.node 14484870400 (.leaf 14466394800) (.leaf 14515300800)) (.node 14632675200 (.leaf 14588333760) (.leaf 14743528800))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 13845031200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 15364308960 (.node 15221052000 (.node 15025701600 (.node 15002187200 (.leaf 14898723840) .empty) (.leaf 15131516400)) (.node 15277011750 (.leaf 15260845600) (.leaf 15325510200))) (.node 15630357600 (.node 15422507100 (.leaf 15400123200) (.leaf 15519504000)) (.node 15778162400 (.leaf 15660590400) (.leaf 15829894080))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 16528271760 (.node 16140284160 (.node 16036820800 (.node 16004488500 (.leaf 15962918400) .empty) (.leaf 16101485400)) (.node 16295479200 (.leaf 16179082920) (.leaf 16474550400))) (.node 16706289600 (.node 16569352800 (.leaf 16554137600) (.leaf 16683466800)) (.node 16731965250 (.leaf 16718738400) (.leaf 16877460600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 15907491600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 14798955600 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 12969871200 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 8465184000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 17692234560 (.node 17353627200 (.node 17126881200 (.node 17071454400 (.leaf 16960600800) .empty) (.leaf 17293161600)) (.node 17548977600 (.leaf 17459442000) (.leaf 17643225600))) (.node 18133315200 (.node 17958283200 (.leaf 17847429600) (.leaf 17988516000)) (.node 18235417200 (.leaf 18157819680) (.leaf 18290844000))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 19088989920 (.node 18914395500 (.node 18802476000 (.node 18760341600 (.leaf 18623404800) .empty) (.leaf 18856197360)) (.node 19011392400 (.leaf 18955965600) (.leaf 19059890850))) (.node 19554575040 (.node 19258293600 (.leaf 19205386200) (.leaf 19399380000)) (.node 19697832000 (.leaf 19621087200) (.leaf 19787367600))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 18332414100 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 40156716600 (.node 39985545600 (.node 39848608800 (.node 39833393600 (.leaf 39807527760) .empty) (.leaf 39962722800)) (.node 40040320320 (.leaf 39997994400) (.leaf 40092052000))) (.node 40406137200 (.node 40239856800 (.leaf 40195515360) (.leaf 40350710400)) (.node 40505905440 (.leaf 40432392000) (.leaf 40572417600))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 41126685600 (.node 40922481600 (.node 40828233600 (.node 40738698000 (.leaf 40632883200) .empty) (.leaf 40884193350)) (.node 40971490560 (.leaf 40932691800) (.leaf 41007304800))) (.node 41514673200 (.node 41267772000 (.leaf 41237539200) (.leaf 41437075680)) (.node 41611670100 (.leaf 41570100000) (.leaf 41902660800))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 40609368800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 39753806400 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 42484642200 (.node 42235221600 (.node 42176534400 (.node 42135453360 (.leaf 42081732000) .empty) (.leaf 42193651500)) (.node 42339146850 (.leaf 42290648400) (.leaf 42368245920))) (.node 42833831040 (.node 42678636000 (.leaf 42537549600) (.leaf 42734062800)) (.node 42960808800 (.leaf 42900343200) (.leaf 42977088000))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 43842598800 (.node 43595697600 (.node 43299416160 (.node 43232904000 (.leaf 43156159200) .empty) (.leaf 43454611200)) (.node 43765001280 (.leaf 43648605000) (.leaf 43794100350))) (.node 44230586400 (.node 43939595700 (.leaf 43898025600) (.leaf 44093649600)) (.node 44563147200 (.leaf 44521577100) (.leaf 44618574000))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 43066623600 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 45560829600 (.node 45161756640 (.node 45006561600 (.node 44865475200 (.leaf 44720676000) .empty) (.leaf 45045360360)) (.node 45394549200 (.leaf 45305013600) (.leaf 45500364000))) (.node 46122025950 (.node 45782536800 (.leaf 45727110000) (.leaf 45976530600)) (.node 46284638400 (.leaf 46170524400) (.leaf 46325719440))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 47075828800 (.node 46849502700 (.node 46713707040 (.node 46558512000 (.leaf 46421575200) .empty) (.leaf 46752505800)) (.node 46946499600 (.leaf 46891072800) (.leaf 47024097120))) (.node 47453868000 (.node 47223633600 (.leaf 47193400800) (.leaf 47334487200)) (.node 47528481000 (.leaf 47489682240) (.leaf 47576979450))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 46379440800 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 44696171520 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 42039597600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 48110462400 (.node 47888755200 (.node 47828289600 (.node 47722474800 (.leaf 47632939200) .empty) (.leaf 47851804000)) (.node 48028780800 (.leaf 47955267360) (.leaf 48055035600))) (.node 48338690400 (.node 48265657440 (.leaf 48221316000) (.leaf 48304456200)) (.node 48387596400 (.leaf 48369120800) (.leaf 48420852480))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 49041632640 (.node 48627779200 (.node 48518870400 (.node 48498450000 (.leaf 48475627200) .empty) (.leaf 48528295200)) (.node 48707366400 (.leaf 48653645040) (.leaf 48886437600))) (.node 49177428300 (.node 49098067200 (.leaf 49080431400) (.leaf 49145096000)) (.node 49274425200 (.leaf 49218998400) (.leaf 49352022720))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 48463178400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 49904905050 (.node 49781793600 (.node 49662412800 (.node 49584815280 (.leaf 49551559200) .empty) (.leaf 49759409700)) (.node 49856406600 (.leaf 49817607840) (.leaf 49884120000))) (.node 50283192960 (.node 50050400400 (.leaf 49921071200) (.leaf 50156215200)) (.node 50529679200 (.leaf 50438388000) (.leaf 50549241600))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 50981570640 (.node 50748778080 (.node 50697046400 (.node 50666616000 (.leaf 50632381800) .empty) (.leaf 50715522000)) (.node 50856220800 (.leaf 50791104000) (.leaf 50881802400))) (.node 51408357000 (.node 51214363200 (.leaf 51085034000) (.leaf 51359858550)) (.node 51473021600 (.leaf 51425992800) (.leaf 51505353900))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 50593583040 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 49521326400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 52087335300 (.node 51912740880 (.node 51861009200 (.node 51826975200 (.leaf 51546924000) .empty) (.leaf 51879484800)) (.node 51990338400 (.leaf 51930648000) (.leaf 52060881600))) (.node 52212045600 (.node 52145533440 (.leaf 52109719200) (.leaf 52184332200)) (.node 52261929720 (.leaf 52248996800) (.leaf 52300728480))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 53005075200 (.node 52720668000 (.node 52611118560 (.node 52583731200 (.leaf 52544606400) .empty) (.leaf 52636984400)) (.node 52814812050 (.leaf 52766313600) (.leaf 52960307400))) (.node 53119029600 (.node 53043447600 (.leaf 53024972000) (.leaf 53076703680)) (.node 53209728000 (.leaf 53184146400) (.leaf 53376008400))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 52317064800 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 54318264000 (.node 54079502400 (.node 53852678880 (.node 53800947200 (.leaf 53753918400) .empty) (.leaf 54007873920)) (.node 54240666480 (.leaf 54207410400) (.leaf 54258573600))) (.node 54539971200 (.node 54415260900 (.leaf 54388807200) (.leaf 54473459040)) (.node 54628654080 (.leaf 54576922400) (.leaf 54774720000))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 55333000800 (.node 55094239200 (.node 54997242300 (.node 54939044160 (.leaf 54911656800) .empty) (.leaf 55023696000)) (.node 55171836720 (.leaf 55142737650) (.leaf 55288233000))) (.node 55625169600 (.node 55404629280 (.leaf 55352897600) (.leaf 55611556000)) (.node 55703934000 (.leaf 55658584800) (.leaf 55870214400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 54872532000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 53542288800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 51524753280 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 47593145600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 16916259360 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 31 50 15829894080) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (31 * maximumGapScale : ℕ) 21
      (50 * (maximumGapScale / 10) : ℕ) 18856197360 =
      [0, 2793510720, 18623404800, 18623404800, 19321782480, 24908803920, 27003936960, 38177979840, 41669868240, 42135453360, 42368245920, 43997793840, 45161756640, 46092926880, 47722474800, 52611118560, 55171836720, 57034177200, 58430932560, 60060480480, 68208220080] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 31 50 18856197360 = 15829894080 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 31 50 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 31 50 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 31 50 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 31 50 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 31 50 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 31 50 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 31 50 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 31 50 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 31 50 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 31 50 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 31 50 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 31 50 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 31 50 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 31 50 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 31 50 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 31 50 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 31 50 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 31 50 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 31 50 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 31 50 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 31 50 20 phases = true := by
  decide +kernel

theorem exactSample_31_50 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((50 : ℕ) : ℝ)/10) =
      ((15829894080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 31 50 (by decide) 15829894080 18856197360 phases ?_ phasesBound witnessGap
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
