import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 581981400 (.node 232792560 (.node 89535600 (.leaf 0) (.leaf 166280400)) (.node 465585120 (.leaf 387987600) (.leaf 543182640))) (.node 775975200 (.node 646646000 (.leaf 626749200) (.leaf 698377680)) (.node 997682400 (.leaf 905304400) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2327925600 (.node 1810608800 (.node 1522105200 (.leaf 1330243200) (.leaf 1551950400)) (.node 1862340480 (.leaf 1829084400) (.leaf 1985583600))) (.node 2560718160 (.node 2494206000 (.leaf 2417461200) (.leaf 2511709200)) (.node 2793510720 (.leaf 2715913200) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1163962800 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3658168800 (.node 3103900800 (.node 2974571600 (.leaf 2871108240) (.leaf 3026303280)) (.node 3354951600 (.leaf 3325608000) (.leaf 3491888400))) (.node 4157010000 (.node 3879876000 (.leaf 3850030800) (.leaf 4073869800)) (.node 4313509200 (.leaf 4190266080) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5173168000 (.node 4888643760 (.node 4822131600 (.leaf 4745386800) (.leaf 4839634800)) (.node 5121436320 (.leaf 5043838800) .empty)) (.node 5431826400 (.node 5302497200 (.leaf 5199033840) (.leaf 5354228880)) (.node 5653533600 (.leaf 5487253200) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4655851200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2845242400 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6484935600 (.node 6177956400 (.node 5986094400 (.leaf 5819814000) (.leaf 6052606560)) (.node 6318655200 (.leaf 6207801600) (.leaf 6401795400))) (.node 7150057200 (.node 6983776800 (.leaf 6518191680) (.leaf 7073312400)) (.node 7371764400 (.leaf 7216569360) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7902694800 (.node 7682154480 (.node 7526959440 (.leaf 7501093600) (.leaf 7630422800)) (.node 7815178800 (.leaf 7759752000) .empty)) (.node 8314020000 (.node 8010802800 (.leaf 7968668400) (.leaf 8147739600)) (.node 8505882000 (.leaf 8380532160) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7449361920 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9477982800 (.node 9311702400 (.node 8729721000 (.leaf 8646580800) (.leaf 8846117280)) (.node 9401238000 (.leaf 9380170800) (.leaf 9441031600))) (.node 9854885040 (.node 9699690000 (.leaf 9544494960) (.leaf 9777287520)) (.node 10010080080 (.leaf 9958348400) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10708457760 (.node 10338728400 (.node 10230620400 (.leaf 10143104400) (.leaf 10296594000)) (.node 10641945600 (.leaf 10475665200) .empty)) (.node 11639628000 (.node 10974506400 (.leaf 10863652800) (.leaf 11057646600)) (.node 11729163600 (.leaf 11708096400) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10087677600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8535727200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5682877200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 12471030000 (.node 12105213120 (.node 11872420560 (.leaf 11805908400) (.leaf 12027615600)) (.node 12338005680 (.leaf 12286274000) (.leaf 12415603200))) (.node 12969871200 (.node 12624519600 (.leaf 12570798240) (.leaf 12803590800)) (.node 13191578400 (.leaf 13036383360) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 14133834000 (.node 13967553600 (.node 13385572200 (.leaf 13302432000) (.leaf 13634992800)) (.node 14057089200 (.leaf 14036022000) (.leaf 14096882800))) (.node 14433138720 (.node 14226212000 (.leaf 14200346160) (.leaf 14355541200)) (.node 14743528800 (.leaf 14665931280) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 13293680400 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 15847801200 (.node 15405390000 (.node 15131516400 (.leaf 14952445200) (.leaf 15364308960)) (.node 15621606000 (.leaf 15519504000) (.leaf 15630357600))) (.node 16385014800 (.node 16295479200 (.leaf 15962918400) (.leaf 16363947600)) (.node 16461759600 (.leaf 16424808400) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 17280370800 (.node 16877460600 (.node 16683466800 (.leaf 16554137600) (.leaf 16761064320)) (.node 17126881200 (.leaf 17071454400) .empty)) (.node 17847429600 (.node 17692234560 (.leaf 17459442000) (.leaf 17733315600)) (.node 18175726800 (.leaf 17958283200) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 16528271760 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 14798955600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 19011392400 (.node 18752734000 (.node 18684666000 (.leaf 18623404800) (.leaf 18701002320)) (.node 18856197360 (.leaf 18789685200) (.leaf 18882063200))) (.node 19454806800 (.node 19205386200 (.leaf 19088989920) (.leaf 19399380000)) (.node 19787367600 (.leaf 19608296400) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 20618769600 (.node 20175355200 (.node 20061241200 (.leaf 20020160160) (.leaf 20119928400)) (.node 20503652400 (.leaf 20286208800) .empty)) (.node 21012591600 (.node 20822001200 (.leaf 20718537840) (.leaf 20951330400)) (.node 21080659600 (.leaf 21028927920) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 19916696800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 22115293200 (.node 21533311800 (.node 21339318000 (.leaf 21184122960) (.leaf 21430609200)) (.node 21782732400 (.leaf 21727305600) (.leaf 21936222000))) (.node 22447854000 (.node 22348085760 (.leaf 22244622400) (.leaf 22389166800)) (.node 22813670880 (.leaf 22503280800) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 23512048560 (.node 23279256000 (.node 23046463440 (.leaf 22946695200) (.leaf 23149926800)) (.node 23408585200 (.leaf 23356853520) .empty)) (.node 23861237400 (.node 23726934000 (.leaf 23667243600) (.leaf 23758534800)) (.node 24075651600 (.leaf 24055231200) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 22831578000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 21117610800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 18290844000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11768957200 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 25219194000 (.node 24676011360 (.node 24443218800 (.leaf 24264147600) (.leaf 24572548000)) (.node 24831206400 (.leaf 24775779600) (.leaf 25159503600))) (.node 25529584080 (.node 25374389040 (.leaf 25274620800) (.leaf 25477852400)) (.node 25684779120 (.leaf 25607181600) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 26438583600 (.node 26086460400 (.node 25995169200 (.leaf 25839974160) (.leaf 26054859600)) (.node 26383156800 (.leaf 26189163000) (.leaf 26403577200))) (.node 27103705200 (.node 26771144400 (.leaf 26538351840) (.leaf 27003936960)) (.node 27455828400 (.leaf 27159132000) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 25736510800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 56335799520 (.node 27805778000 (.node 27602546400 (.leaf 27547119600) (.leaf 27702314640)) (.node 27935107200 (.leaf 27857509680) (.leaf 56212556400))) (.node 56646189600 (.node 56387531200 (.leaf 56369055600) (.leaf 56421565200)) (.node 56867896800 (.leaf 56676034800) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 57551494000 (.node 57422164800 (.node 57266969760 (.leaf 57200457600) (.leaf 57292835600)) (.node 57533018400 (.leaf 57499762320) .empty)) (.node 57654957360 (.node 57581924400 (.leaf 57571390800) (.leaf 57616158600)) (.node 57810152400 (.leaf 57732554880) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 57034177200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 27487429200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 59003960400 (.node 58696981200 (.node 58540482000 (.leaf 58198140000) (.leaf 58663725120)) (.node 58749490800 (.leaf 58715456800) (.leaf 58974115200))) (.node 59620761200 (.node 59528383200 (.leaf 59362102800) (.leaf 59594895360)) (.node 59750090400 (.leaf 59672492880) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 60138078000 (.node 59909850000 (.node 59879419600 (.leaf 59860944000) (.leaf 59899316400)) (.node 60060480480 (.leaf 59944084200) .empty)) (.node 61024906800 (.node 60526065600 (.leaf 60359785200) (.leaf 60991650720)) (.node 61331886000 (.leaf 61302040800) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 59827687920 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 62188869600 (.node 61948686800 (.node 61856308800 (.leaf 61812550800) (.leaf 61922820960)) (.node 62078016000 (.leaf 62000418480) (.leaf 62155613520))) (.node 62272009800 (.node 62227242000 (.leaf 62207345200) (.leaf 62237775600)) (.node 62687710800 (.leaf 62466003600) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 63785161440 (.node 63607143600 (.node 63319576320 (.leaf 63122598000) (.leaf 63352832400)) (.node 63659811600 (.leaf 63629966400) .empty)) (.node 64250746560 (.node 64140476400 (.leaf 64017954000) (.leaf 64184234400)) (.node 64328344080 (.leaf 64276612400) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 62853991200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 61690028400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 58031859600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 64849356000 (.node 64555167600 (.node 64516795200 (.leaf 64483539120) (.leaf 64535270800)) (.node 64599935400 (.leaf 64565701200) (.leaf 64793929200))) (.node 65450523600 (.node 65181916800 (.leaf 65015636400) (.leaf 65440575200)) (.node 65680758000 (.leaf 65647501920) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 66811464720 (.node 66578672160 (.node 66345879600 (.leaf 65957892000) (.leaf 66501074640)) (.node 66656269680 (.leaf 66604538000) (.leaf 66733867200))) (.node 67177281600 (.node 66863196400 (.leaf 66844720800) (.leaf 66883093200)) (.node 67509842400 (.leaf 67203536400) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 65935069200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 68829000240 (.node 68091823800 (.node 67975427520 (.leaf 67778449200) (.leaf 68008683600)) (.node 68285817600 (.leaf 68262994800) (.leaf 68673805200))) (.node 69061792800 (.node 68932463600 (.leaf 68906597760) (.leaf 68984195280)) (.node 69172646400 (.leaf 69139390320) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 70106374800 (.node 69632362800 (.node 69505207200 (.leaf 69211018800) (.leaf 69531462000)) (.node 70096426400 (.leaf 69837768000) .empty)) (.node 70590920400 (.node 70336609200 (.leaf 70303353120) (.leaf 70419749400)) (.node 71001730800 (.leaf 70613743200) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 69191122000 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 67768500800 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 71538944400 (.node 71312120880 (.node 71234523360 (.leaf 71156925840) (.leaf 71260389200)) (.node 71467315920 (.leaf 71389718400) (.leaf 71500572000))) (.node 72434300400 (.node 71960288400 (.leaf 71833132800) (.leaf 72165693600)) (.node 72664534800 (.leaf 72594522000) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 73717644000 (.node 73484851440 (.node 73329656400 (.leaf 72941668800) (.leaf 73458985600)) (.node 73588314800 (.leaf 73562448960) .empty)) (.node 74288214000 (.node 74028034080 (.leaf 73795241520) (.leaf 74161058400)) (.node 74762226000 (.leaf 74493619200) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 72747675000 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 75916240400 (.node 75657582000 (.node 75075600600 (.leaf 74992460400) (.leaf 75269594400)) (.node 75812777040 (.leaf 75786911200) (.leaf 75890374560))) (.node 76616139600 (.node 76123167120 (.leaf 76045569600) (.leaf 76488984000)) (.node 77090151600 (.leaf 76821544800) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 78218300160 (.node 77752715040 (.node 77597520000 (.leaf 77403526200) (.leaf 77726849200)) (.node 78140702640 (.leaf 77985507600) .empty)) (.node 78816909600 (.node 78373495200 (.leaf 78244166000) (.leaf 78650629200)) (.node 79149470400 (.leaf 78880863600) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 77320386000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 74922447600 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 71131060000 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 64405941600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 24110658000 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 44 5 23279256000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (44 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 20951330400 =
      [0, 0, 1163962800, 1163962800, 24443218800, 24443218800, 29099070000, 37246809600, 37246809600, 38410772400, 38410772400, 43066623600, 55870214400, 65181916800, 65181916800, 71001730800, 80313433200, 83805321600, 83805321600, 93117024000, 93117024000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 44 5 20951330400 = 23279256000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 44 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 44 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 44 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 44 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 44 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 44 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 44 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 44 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 44 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 44 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 44 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 44 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 44 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 44 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 44 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 44 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 44 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 44 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 44 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 44 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 44 5 20 phases = true := by
  decide +kernel

theorem exactSample_44_5 :
    ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((23279256000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 44 5 (by decide) 23279256000 20951330400 phases ?_ phasesBound witnessGap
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
