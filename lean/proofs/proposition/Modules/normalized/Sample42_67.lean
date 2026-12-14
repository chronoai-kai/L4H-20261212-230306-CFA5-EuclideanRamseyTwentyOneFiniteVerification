import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 698377680 (.node 304421040 (.node 232792560 (.leaf 53721360) (.leaf 287567280)) (.node 465585120 (.leaf 349188840) .empty)) (.node 994659120 (.node 931170240 (.leaf 853572720) (.leaf 989368380)) (.node 1333266480 (.leaf 1163962800) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1978736760 (.node 1707145440 (.node 1629547920 (.leaf 1502570160) (.leaf 1671873840)) (.node 1862340480 (.leaf 1801079280) .empty)) (.node 2274204240 (.node 2119637520 (.leaf 2095133040) (.leaf 2250328080)) (.node 2560718160 (.leaf 2327925600) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1396755360 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3491888400 (.node 3103900800 (.node 2909907000 (.leaf 2793510720) (.leaf 3026303280)) (.node 3384445680 (.leaf 3259095840) .empty)) (.node 4190266080 (.node 3647083440 (.leaf 3601437840) (.leaf 3957473520)) (.node 4494687120 (.leaf 4423058640) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5179634460 (.node 5043838800 (.node 4655851200 (.leaf 4539454920) (.leaf 4888643760)) (.node 5162517360 (.leaf 5121436320) .empty)) (.node 5604928560 (.node 5523532560 (.leaf 5354228880) (.leaf 5587021440)) (.node 5819814000 (.leaf 5692836240) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4500656160 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2725042320 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6459993540 (.node 6200747280 (.node 6038912880 (.leaf 6031443600) (.leaf 6052606560)) (.node 6440594160 (.leaf 6285399120) .empty)) (.node 6947020080 (.node 6715170000 (.leaf 6518191680) (.leaf 6750984240)) (.node 7100173080 (.leaf 6983776800) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7837349520 (.node 7574711760 (.node 7265578320 (.leaf 7216569360) (.leaf 7449361920)) (.node 7825411440 (.leaf 7682154480) .empty)) (.node 8535727200 (.node 8380532160 (.leaf 8147739600) (.leaf 8476387920)) (.node 8684953200 (.leaf 8613324720) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7138971840 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9660891240 (.node 9311702400 (.node 9078909840 (.leaf 8846117280) (.leaf 9234104880)) (.node 9544494960 (.leaf 9352783440) .empty)) (.node 9932482560 (.node 9795194640 (.leaf 9777287520) (.leaf 9883102320)) (.node 10052406000 (.leaf 10010080080) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10905436080 (.node 10630860240 (.node 10391013360 (.leaf 10242872640) (.leaf 10560317040)) (.node 10708457760 (.leaf 10650259620) .empty)) (.node 11174042880 (.node 10941250320 (.leaf 10913862960) .empty) (.node 11406835440 (.leaf 11290439160) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10221709680 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8729721000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5862139920 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 12105213120 (.node 12015677520 (.node 11872420560 (.leaf 11790258480) (.leaf 11930618700)) (.node 12092960880 (.leaf 12027615600) .empty)) (.node 12803590800 (.node 12411519120 (.leaf 12338005680) (.leaf 12570798240)) (.node 13113980880 (.leaf 13036383360) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 13967553600 (.node 13501968480 (.node 13269175920 (.leaf 13210977780) (.leaf 13424370960)) (.node 13851157320 (.leaf 13734761040) .empty)) (.node 14411975760 (.node 14227733520 (.leaf 14200346160) (.leaf 14236160400)) (.node 14510736240 (.leaf 14433138720) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 13125918960 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 15104129040 (.node 14919886800 (.node 14821126320 (.leaf 14750583120) (.leaf 14898723840)) (.node 15095702160 (.leaf 15089190480) .empty)) (.node 15480705240 (.node 15346401840 (.leaf 15131516400) (.leaf 15364308960)) (.node 15829894080 (.leaf 15597101520) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 16761064320 (.node 16295479200 (.node 16205943600 (.leaf 16062686640) (.leaf 16217881680)) (.node 16665208560 (.leaf 16528271760) .empty)) (.node 17316185040 (.node 17238901680 (.leaf 16993856880) (.leaf 17304246960)) (.node 17459442000 (.leaf 17401243860) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 15907491600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 14581279440 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 18390612240 (.node 18002624640 (.node 17692234560 (.leaf 17557459920) (.leaf 17925027120)) (.node 18157819680 (.leaf 18041423400) .empty)) (.node 18701002320 (.node 18623404800 (.leaf 18426426480) (.leaf 18681602940)) (.node 18940849200 (.leaf 18771545520) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 19554575040 (.node 19399380000 (.node 19279456560 (.leaf 19110152880) (.leaf 19321782480)) (.node 19536667920 (.leaf 19448760240) .empty)) (.node 20097757680 (.node 19979079120 (.leaf 19787367600) (.leaf 20020160160)) (.node 20485745280 (.leaf 20252952720) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 19088989920 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 21494513040 (.node 20855474640 (.node 20718537840 (.leaf 20646909360) (.leaf 20796135360)) (.node 21184122960 (.leaf 20951330400) .empty)) (.node 22115293200 (.node 21757150800 (.leaf 21649708080) (.leaf 21882500640)) (.node 22348085760 (.leaf 22231689480) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 22871869020 (.node 22703400720 (.node 22580878320 (.leaf 22416554160) (.leaf 22616692560)) (.node 22867392240 (.leaf 22813670880) .empty)) (.node 23279256000 (.node 23046463440 (.leaf 22891268400) .empty) (.node 23300418960 (.leaf 23292949680) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 22384842480 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 20602141560 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 17541604080 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11717225520 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 23977633680 (.node 23726934000 (.node 23512048560 (.leaf 23469722640) (.leaf 23639026320)) (.node 23808330000 (.leaf 23744841120) .empty)) (.node 24443218800 (.node 24210426240 (.leaf 24152228100) (.leaf 24288023760)) (.node 24792407640 (.leaf 24676011360) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 25730424720 (.node 25374389040 (.node 24908803920 (.leaf 24837175440) (.leaf 25141596480)) (.node 25684779120 (.leaf 25432587180) .empty)) (.node 26227961760 (.node 25947416880 (.leaf 25839974160) (.leaf 26072766720)) (.node 26421955560 (.leaf 26305559280) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 24831206400 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 27353125800 (.node 27057658320 (.node 26771144400 (.leaf 26606820240) (.leaf 27003936960)) (.node 27236729520 (.leaf 27081534480) .empty)) (.node 27702314640 (.node 27530783280 (.leaf 27469522080) (.leaf 27659988720)) (.node 27849341520 (.leaf 27829292400) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 28982673720 (.node 28400692320 (.node 28167899760 (.leaf 27998596080) (.leaf 28337203440)) (.node 28866277440 (.leaf 28633484880) .empty)) (.node 29564655120 (.node 29099070000 (.leaf 29044295280) (.leaf 29278141200)) (.node 29797447680 (.leaf 29622853260) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 27935107200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 26538351840 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 61224443280 (.node 60817056300 (.node 30263032800 (.leaf 30137682960) (.leaf 60758858160)) (.node 61114893840 (.leaf 60991650720) .empty)) (.node 62097415380 (.node 61457235840 (.leaf 61331886000) (.leaf 61922820960)) (.node 62388406080 (.leaf 62155613520) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 63319576320 (.node 62853991200 (.node 62675973360 (.leaf 62621198640) (.leaf 62737594920)) (.node 63213761520 (.leaf 63086783760) .empty)) (.node 63785161440 (.node 63552368880 (.leaf 63383065200) (.leaf 63721672560)) (.node 63890976240 (.leaf 63870927120) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 62442127440 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 65181916800 (.node 64662610320 (.node 64367142840 (.leaf 64250746560) (.leaf 64483539120)) (.node 64949124240 (.leaf 64716331680) .empty)) (.node 65880294480 (.node 65647501920 (.leaf 65414709360) (.leaf 65772851760)) (.node 66035489520 (.leaf 65989843920) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 66927861000 (.node 66866239440 (.node 66578672160 (.leaf 66345879600) (.leaf 66811464720)) (.node 66889062240 (.leaf 66883093200) .empty)) (.node 67432244880 (.node 67277049840 (.leaf 67044257280) .empty) (.node 67568040540 (.leaf 67509842400) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 66287681460 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 64017954000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 30030240240 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 68285817600 (.node 68081242320 (.node 67975427520 (.leaf 67911938640) (.leaf 67993334640)) (.node 68250546000 (.leaf 68208220080) .empty)) (.node 68673805200 (.node 68427318960 (.leaf 68419849680) (.leaf 68441012640)) (.node 68829000240 (.leaf 68698309680) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 69604975440 (.node 69303714480 (.node 69016867920 (.leaf 68906597760) (.leaf 69139390320)) (.node 69488579160 (.leaf 69372182880) .empty)) (.node 70070560560 (.node 69837768000 (.leaf 69682572960) (.leaf 69963117840)) (.node 70536145680 (.leaf 70225755600) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 68852876400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 71700108480 (.node 71234523360 (.node 71073359280 (.leaf 71001730800) (.leaf 71118127080)) (.node 71622510960 (.leaf 71467315920) .empty)) (.node 72102204720 (.node 71758306620 (.leaf 71741189520) (.leaf 71932901040)) (.node 72183600720 (.leaf 72165693600) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 72779419440 (.node 72610115760 (.node 72398486160 (.leaf 72320888640) (.leaf 72440812080)) (.node 72631278720 (.leaf 72617585040) .empty)) (.node 73038665700 (.node 73019266320 (.leaf 72864071280) .empty) (.node 73293842160 (.leaf 73096863840) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 72271508400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 70768938240 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 74162808720 (.node 73795241520 (.node 73678845240 (.leaf 73562448960) (.leaf 73717644000)) (.node 74028034080 (.leaf 73844250480) .empty)) (.node 74404083600 (.node 74260826640 (.leaf 74178664560) (.leaf 74319024780)) (.node 74726411760 (.leaf 74416021680) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 75514325040 (.node 75263625360 (.node 75114399360 (.leaf 75055060080) (.leaf 75191996880)) (.node 75424789440 (.leaf 75308393160) .empty)) (.node 76123167120 (.node 75812777040 (.leaf 75657582000) (.leaf 75890374560)) (.node 76355959680 (.leaf 76239563400) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 74959204320 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 77138989200 (.node 76821544800 (.node 76631078160 (.leaf 76588752240) (.leaf 76800381840)) (.node 76969685520 (.leaf 76899142320) .empty)) (.node 77484108240 (.node 77287129920 (.leaf 77209532400) (.leaf 77308292880)) (.node 77519922480 (.leaf 77492535120) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 78594349680 (.node 78368930640 (.node 77985507600 (.leaf 77869111320) (.leaf 78295897680)) (.node 78509290860 (.leaf 78451092720) .empty)) (.node 78916677840 (.node 78683885280 (.leaf 78606287760) .empty) (.node 79149470400 (.leaf 78990191280) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 77752715040 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 76373866800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 73329656400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 67742634960 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 23434451040 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 42 67 22348085760) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (42 * maximumGapScale : ℕ) 21
      (67 * (maximumGapScale / 10) : ℕ) 3026303280 =
      [0, 6983776800, 29331862560, 29331862560, 31659788160, 34918884000, 36315639360, 46092926880, 53076703680, 55870214400, 62388406080, 62853991200, 64250746560, 65181916800, 72165693600, 74028034080, 78218300160, 79149470400, 80546225760, 83805321600, 94513779360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 42 67 3026303280 = 22348085760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 42 67 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 42 67 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 42 67 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 42 67 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 42 67 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 42 67 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 42 67 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 42 67 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 42 67 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 42 67 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 42 67 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 42 67 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 42 67 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 42 67 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 42 67 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 42 67 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 42 67 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 42 67 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 42 67 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 42 67 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 42 67 20 phases = true := by
  decide +kernel

theorem exactSample_42_67 :
    ramseyMaxGap ((42 : ℕ) : ℝ) 21 (((67 : ℕ) : ℝ)/10) =
      ((22348085760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 42 67 (by decide) 22348085760 3026303280 phases ?_ phasesBound witnessGap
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
