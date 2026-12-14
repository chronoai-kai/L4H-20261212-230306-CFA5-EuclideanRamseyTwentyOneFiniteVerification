import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 261891630 (.node 63488880 (.node 25865840 (.leaf 0) (.leaf 51731680)) (.node 166280400 (.leaf 77597520) (.leaf 232792560))) (.node 359770320 (.node 290990700 (.leaf 271591320) (.leaf 336255920)) (.node 387987600 (.leaf 365816880) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 631865520 (.node 561440880 (.node 532097280 (.leaf 465585120) (.leaf 543182640)) (.node 588828240 (.leaf 581981400) .empty)) (.node 731633760 (.node 656051760 (.leaf 646646000) (.leaf 698377680)) (.node 869909040 (.leaf 853572720) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 432329040 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1090449360 (.node 931170240 (.node 897914160 (.leaf 892371480) (.leaf 902071170)) (.node 957036080 (.leaf 952333200) .empty)) (.node 1202761560 (.node 1112231120 (.leaf 1097450640) (.leaf 1163962800)) (.node 1241560320 (.leaf 1222160940) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 1465223760 (.node 1319157840 (.node 1290940560 (.leaf 1267426160) (.leaf 1296987120)) (.node 1422621200 (.leaf 1396755360) .empty)) (.node 1563035760 (.node 1513151640 (.leaf 1492611120) (.leaf 1551950400)) (.node 1587222000 (.leaf 1577816240) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1248614640 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 872972100 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 1883503440 (.node 1823541720 (.node 1733011280 (.leaf 1662804000) (.leaf 1762572240)) (.node 1862340480 (.leaf 1833241410) .empty)) (.node 2095133040 (.node 1939938000 (.leaf 1888206320) (.leaf 2028620880)) (.node 2172730560 (.leaf 2153331180) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 2427693840 (.node 2327925600 (.node 2228157360 (.leaf 2198596400) (.leaf 2250328080)) (.node 2369006640 (.leaf 2341619280) .empty)) (.node 2476066320 (.node 2462700240 (.leaf 2444321880) (.leaf 2473420950)) (.node 2502520020 (.leaf 2483120640) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 2179784880 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 2819376560 (.node 2693742480 (.node 2593974240 (.leaf 2560718160) (.leaf 2683240560)) (.node 2814673680 (.leaf 2793510720) .empty)) (.node 3026303280 (.node 2893278960 (.leaf 2871108240) (.leaf 2959791120)) (.node 3084501420 (.leaf 3078034960) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 3272789520 (.node 3142699560 (.node 3113600490 (.leaf 3110955120) (.leaf 3129766640)) (.node 3245402160 (.leaf 3159327600) .empty)) (.node 3407236560 (.node 3358864080 (.leaf 3336693360) (.leaf 3388425040)) (.node 3433690260 (.leaf 3414290880) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 3103900800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 2508986480 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 1629547920 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 3924217440 (.node 3698815120 (.node 3608284680 (.leaf 3558400560) (.leaf 3647083440)) (.node 3724680960 (.leaf 3703518000) (.leaf 3824449200))) (.node 4035071040 (.node 3999799440 (.leaf 3957473520) (.leaf 4009205200)) (.node 4044770730 (.leaf 4042125360) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 4276031760 (.node 4149185040 (.node 4090497840 (.leaf 4073869800) (.leaf 4121797680)) (.node 4267863600 (.leaf 4190266080) .empty)) (.node 4345461120 (.node 4319595280 (.leaf 4290034320) (.leaf 4338406800)) (.node 4384259880 (.leaf 4364860500) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 4055491440 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 4684950270 (.node 4629985360 (.node 4489570800 (.leaf 4474790320) (.leaf 4578253680)) (.node 4655851200 (.leaf 4634688240) .empty)) (.node 4785180400 (.node 4694649960 (.leaf 4689107280) (.leaf 4755619440)) (.node 4888643760 (.leaf 4855387680) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 5054924160 (.node 5005040040 (.node 4955155920 (.leaf 4940375440) (.leaf 4966241280)) (.node 5052967920 (.leaf 5025580560) .empty)) (.node 5227251120 (.node 5121436320 (.leaf 5095570480) (.leaf 5221204560)) (.node 5276631360 (.leaf 5250765520) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 4930969680 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 4423058640 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 5587021440 (.node 5509423920 (.node 5354228880 (.leaf 5315430120) (.leaf 5420741040)) (.node 5565858480 (.leaf 5561155600) .empty)) (.node 5645219580 (.node 5620277520 (.leaf 5616120510) (.leaf 5625820200)) (.node 5664618960 (.leaf 5648282640) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 5936210280 (.node 5886326160 (.node 5868822960 (.leaf 5862139920) (.leaf 5871545680)) (.node 5929363440 (.leaf 5901976080) .empty)) (.node 6085862640 (.node 5986094400 (.leaf 5975009040) (.leaf 6052606560)) (.node 6156069920 (.leaf 6130204080) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 5819814000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 6440594160 (.node 6256300050 (.node 6227200980 (.leaf 6181935760) (.leaf 6246600360)) (.node 6351911280 (.leaf 6285399120) .empty)) (.node 6518191680 (.node 6466460000 (.leaf 6454702800) (.leaf 6492325840)) (.node 6556990440 (.leaf 6551447760) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 6833146320 (.node 6776850080 (.node 6634587960 (.leaf 6595789200) (.leaf 6750984240)) (.node 6805758960 (.leaf 6793310160) .empty)) (.node 6917264640 (.node 6896479590 (.leaf 6867380520) (.leaf 6906179280)) (.node 7061374320 (.leaf 7017032880) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 6576389820 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 6158421360 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 5296030740 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 3491888400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 7461614160 (.node 7283081520 (.node 7216569360 (.leaf 7116801120) (.leaf 7241073840)) (.node 7385873040 (.leaf 7371764400) (.leaf 7449361920))) (.node 7682154480 (.node 7507560060 (.leaf 7482618000) (.leaf 7526959440)) (.node 7798550760 (.leaf 7709541840) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 8047971360 (.node 7914947040 (.node 7856748900 (.leaf 7837349520) (.leaf 7881690960)) (.node 7992544560 (.leaf 7978435920) .empty)) (.node 16353677340 (.node 16328735280 (.leaf 8147739600) (.leaf 16334277960)) (.node 16528271760 (.leaf 16373076720) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 7827649830 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 16694552160 (.node 16610433840 (.node 16580003440 (.leaf 16570597680) (.leaf 16583046480)) (.node 16683466800 (.leaf 16644668040) .empty)) (.node 16838661840 (.node 16794320400 (.leaf 16761064320) (.leaf 16797821040)) (.node 16866879120 (.leaf 16864527680) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 17163160560 (.node 17018361360 (.node 16964757810 (.leaf 16955058120) (.leaf 16993856880)) (.node 17149051920 (.leaf 17060369040) .empty)) (.node 17304246960 (.node 17259905520 (.leaf 17226649440) (.leaf 17284847580)) (.node 17486829360 (.leaf 17459442000) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 16894088640 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 16554137600 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 17725490640 (.node 17634036420 (.node 17604937350 (.leaf 17575838280) (.leaf 17614637040)) (.node 17692234560 (.leaf 17658978480) .empty)) (.node 17825258880 (.node 17769832080 (.leaf 17755723440) (.leaf 17798049360)) (.node 18024795360 (.leaf 17925027120) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 18274215960 (.node 18216017820 (.node 18157819680 (.leaf 18094330800) (.leaf 18191075760)) (.node 18245116890 (.leaf 18235417200) .empty)) (.node 18565206660 (.node 18390612240 (.leaf 18363224880) (.leaf 18545807280)) (.node 18611152560 (.leaf 18590148720) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 18080222160 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 19011392400 (.node 18856197360 (.node 18701002320 (.leaf 18686893680) (.leaf 18739801080)) (.node 18983175120 (.leaf 18955965600) .empty)) (.node 19205386200 (.node 19166587440 (.leaf 19055733840) (.leaf 19176287130)) (.node 19294395120 (.leaf 19267007760) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 19618063920 (.node 19521318960 (.node 19496376900 (.leaf 19476977520) (.leaf 19515776280)) (.node 19606306720 (.leaf 19554575040) .empty)) (.node 19816466670 (.node 19720855440 (.leaf 19632172560) (.leaf 19787367600)) (.node 19887135840 (.leaf 19826166360) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 19321782480 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 18623404800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 17514216720 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 20086672320 (.node 19983403440 (.node 19916696800 (.leaf 19914345360) (.leaf 19942562640)) (.node 20020160160 (.leaf 19986904080) .empty)) (.node 20170790640 (.node 20136556440 (.leaf 20097757680) (.leaf 20143403280)) (.node 20201221040 (.leaf 20186440560) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 20452489200 (.node 20408147760 (.node 20227086880 (.leaf 20210626800) (.leaf 20252952720)) (.node 20446946520 (.leaf 20427547140) .empty)) (.node 20549234160 (.node 20506908240 (.leaf 20485745280) (.leaf 20511611120)) (.node 20652025680 (.leaf 20563342800) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 20203943760 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 20873732880 (.node 20822001200 (.node 20757336600 (.leaf 20747636910) (.leaf 20776735980)) (.node 20851562160 (.leaf 20845515600) .empty)) (.node 21047186160 (.node 21017842560 (.leaf 20951330400) (.leaf 21028927920)) (.node 21074573520 (.leaf 21067726680) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 21358717380 (.node 21184122960 (.node 21132391280 (.leaf 21117610800) (.leaf 21141797040)) (.node 21287586320 (.leaf 21217379040) .empty)) (.node 21416915520 (.node 21383659440 (.leaf 21378116760) (.leaf 21387816450)) (.node 21442781360 (.leaf 21438078480) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 21106525440 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 20718537840 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 21727305600 (.node 21649708080 (.node 21583195920 (.leaf 21576194640) (.leaf 21597976400)) (.node 21707906220 (.leaf 21688506840) .empty)) (.node 21782732400 (.node 21753171440 (.leaf 21734359920) (.leaf 21766104360)) (.node 21804903120 (.leaf 21796734960) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 22037695680 (.node 21982268880 (.node 21923581680 (.leaf 21908366480) (.leaf 21950969040)) (.node 22027995990 (.leaf 21998896920) .empty)) (.node 22115293200 (.node 22063561520 (.leaf 22048781040) (.leaf 22072967280)) (.node 22248317520 (.leaf 22148549280) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 21882500640 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 22658475840 (.node 22514366160 (.node 22373951600 (.leaf 22369248720) (.leaf 22425683280)) (.node 22639076460 (.leaf 22580878320) .empty)) (.node 22736073360 (.node 22684341680 (.leaf 22665530160) (.leaf 22713902640)) (.node 22827364560 (.leaf 22813670880) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 22994731760 (.node 22961811600 (.node 22930067160 (.leaf 22913439120) (.leaf 22959166230)) (.node 22988265300 (.leaf 22968865920) .empty)) (.node 23253390160 (.node 23168985840 (.leaf 23046463440) (.leaf 23179487760)) (.node 23279256000 (.leaf 23258093040) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 22854751920 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 22348085760 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 21494513040 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 19890830960 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 7089591600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 13 21 6518191680) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (13 * maximumGapScale : ℕ) 21
      (21 * (maximumGapScale / 10) : ℕ) 7682154480 =
      [0, 0, 2793510720, 9311702400, 9311702400, 9311702400, 12105213120, 12105213120, 17692234560, 17692234560, 19088989920, 19088989920, 20020160160, 20020160160, 20951330400, 20951330400, 23744841120, 23744841120, 25607181600, 25607181600, 26072766720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 13 21 7682154480 = 6518191680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 13 21 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 13 21 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 13 21 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 13 21 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 13 21 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 13 21 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 13 21 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 13 21 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 13 21 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 13 21 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 13 21 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 13 21 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 13 21 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 13 21 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 13 21 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 13 21 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 13 21 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 13 21 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 13 21 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 13 21 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 13 21 20 phases = true := by
  decide +kernel

theorem exactSample_13_21 :
    ramseyMaxGap ((13 : ℕ) : ℝ) 21 (((21 : ℕ) : ℝ)/10) =
      ((6518191680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 13 21 (by decide) 6518191680 7682154480 phases ?_ phasesBound witnessGap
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
