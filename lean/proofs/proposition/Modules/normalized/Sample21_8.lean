import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 465585120 (.node 169303680 (.node 87297210 (.leaf 0) (.leaf 116396280)) (.node 310390080 (.leaf 301260960) .empty)) (.node 698377680 (.node 637116480 (.leaf 620780160) .empty) (.node 775975200 (.leaf 756575820) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1163962800 (.node 1047566520 (.node 931170240 (.leaf 888844320) .empty) (.node 1150269120 (.leaf 1134863730) .empty)) (.node 1513151640 (.node 1396755360 (.leaf 1241560320) .empty) (.node 1629547920 (.leaf 1608384960) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 814773960 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2058376320 (.node 1862340480 (.node 1804142340 (.leaf 1784742960) .empty) (.node 2017535520 (.leaf 1999277280) .empty)) (.node 2148854400 (.node 2113040160 (.leaf 2095133040) .empty) (.node 2220482880 (.leaf 2184668640) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2473420950 (.node 2363739840 (.node 2327925600 (.leaf 2292111360) .empty) (.node 2454903360 (.leaf 2444321880) .empty)) (.node 2638315680 (.node 2560718160 (.leaf 2483120640) .empty) (.node 2848285440 (.leaf 2793510720) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2256297120 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1735362720 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 3176933760 (.node 3047466240 (.node 3026303280 (.leaf 2948705760) .empty) (.node 3174444000 (.leaf 3142699560) .empty)) (.node 3433690260 (.node 3259095840 (.leaf 3210086880) .empty) (.node 3724680960 (.leaf 3491888400) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 4035071040 (.node 3893984640 (.node 3841077240 (.leaf 3811978170) .empty) (.node 4025941920 (.leaf 3957473520) .empty)) (.node 4345461120 (.node 4306662360 (.leaf 4190266080) .empty) (.node 4481256780 (.leaf 4423058640) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 3767006880 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 4859544690 (.node 4631346720 (.node 4613525280 (.leaf 4539454920) .empty) (.node 4772247480 (.leaf 4655851200) .empty)) (.node 4966241280 (.node 4888643760 (.leaf 4874950080) .empty) (.node 5199033840 (.leaf 5121436320) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 5742216480 (.node 5528823300 (.node 5354228880 (.leaf 5333065920) .empty) (.node 5723958240 (.leaf 5587021440) .empty)) (.node 5873535360 (.node 5819814000 (.leaf 5783057280) .empty) (.node 5945163840 (.leaf 5909349600) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 5237832600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 4500656160 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 2851708860 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 6198101910 (.node 6124235040 (.node 6052606560 (.leaf 6016792320) (.leaf 6088420800)) (.node 6179584320 (.leaf 6169002840) .empty)) (.node 6362996640 (.node 6285399120 (.leaf 6207801600) .empty) (.node 6576389820 (.leaf 6518191680) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 6983776800 (.node 6867380520 (.node 6772147200 (.leaf 6750984240) .empty) (.node 6901614720 (.leaf 6899124960) .empty)) (.node 7245668430 (.node 7216569360 (.leaf 7204317120) .empty) (.node 7491687840 (.leaf 7449361920) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 6673386720 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 7914947040 (.node 7682154480 (.node 7623956340 (.leaf 7618665600) .empty) (.node 7759752000 (.leaf 7750622880) .empty)) (.node 8205937740 (.node 8147739600 (.leaf 8070142080) .empty) (.node 8264135880 (.leaf 8211228480) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 8846117280 (.node 8584225650 (.node 8380532160 (.leaf 8356027680) .empty) (.node 8613324720 (.leaf 8599631040) .empty)) (.node 8962513560 (.node 8928279360 (.leaf 8923714800) .empty) (.node 9078909840 (.leaf 9057746880) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 8338206240 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 7565758200 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 9669844800 (.node 9466897440 (.node 9311702400 (.leaf 9253504260) .empty) (.node 9634030560 (.leaf 9544494960) .empty)) (.node 9777287520 (.node 9741473280 (.leaf 9705659040) .empty) (.node 9848916000 (.leaf 9813101760) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 10301070780 (.node 10010080080 (.node 9932482560 (.leaf 9922782870) .empty) (.node 10242872640 (.leaf 10087677600) .empty)) (.node 10496828160 (.node 10475665200 (.leaf 10398067680) .empty) (.node 10623805920 (.leaf 10592061480) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 9884730240 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 11174042880 (.node 10928998080 (.node 10708457760 (.leaf 10630860240) .empty) (.node 10970349390 (.leaf 10941250320) .empty)) (.node 11343346560 (.node 11290439160 (.leaf 11216368800) .empty) (.node 11406835440 (.leaf 11348637300) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 23744841120 (.node 23306643360 (.node 11639628000 (.leaf 11484432960) .empty) (.node 23570246700 (.leaf 23512048560) .empty)) (.node 23861237400 (.node 23829492960 (.leaf 23793850080) .empty) (.node 23977633680 (.leaf 23956470720) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 11475303840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 10626295680 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 9195306120 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 5980978080 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 24559615080 (.node 24365621280 (.node 24155651520 (.leaf 24152228100) (.leaf 24210426240)) (.node 24549033600 (.leaf 24530516010) .empty)) (.node 24747639840 (.node 24711825600 (.leaf 24676011360) .empty) (.node 24819268320 (.leaf 24783454080) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 25199794620 (.node 24926711040 (.node 24908803920 (.leaf 24890896800) .empty) (.node 25141596480 (.leaf 25004659680) .empty)) (.node 25257992760 (.node 25219194000 (.leaf 25215109920) .empty) (.node 25374389040 (.leaf 25268574240) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 24855082560 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 25853667840 (.node 25607181600 (.node 25578082530 (.leaf 25490785320) .empty) (.node 25839974160 (.leaf 25762376640) .empty)) (.node 26072766720 (.node 25988114880 (.leaf 25956370440) .empty) (.node 26182316160 (.leaf 26115092640) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 26693546880 (.node 26366820480 (.node 26305559280 (.leaf 26247361140) .empty) (.node 26538351840 (.leaf 26383156800) .empty)) (.node 26916639750 (.node 26887540680 (.leaf 26834633280) .empty) (.node 27003936960 (.leaf 26926339440) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 26227961760 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 25395552000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 27702314640 (.node 27469522080 (.node 27294927660 (.leaf 27236729520) .empty) (.node 27585918360 (.leaf 27554173920) .empty)) (.node 27876909060 (.node 27788080320 (.leaf 27779912160) .empty) (.node 27935107200 (.leaf 27880332480) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 28472320800 (.node 28284296040 (.node 28273714560 (.leaf 28255196970) .empty) (.node 28436506560 (.leaf 28400692320) .empty)) (.node 28579763520 (.node 28543949280 (.leaf 28508135040) .empty) (.node 28633484880 (.leaf 28615577760) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 28090302240 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 28939790880 (.node 28749881160 (.node 28729340640 (.leaf 28687206240) .empty) (.node 28924475580 (.leaf 28866277440) .empty)) (.node 28993255200 (.node 28982673720 (.leaf 28943874960) .empty) (.node 29099070000 (.leaf 29057988960) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 29564655120 (.node 29302763490 (.node 29215466280 (.leaf 29176667520) .empty) (.node 29487057600 (.leaf 29331862560) .empty)) (.node 29712795840 (.node 29681051400 (.leaf 29642252640) .empty) (.node 29839773600 (.leaf 29797447680) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 29120232960 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 28651392000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 27031324320 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 30559314240 (.node 30263032800 (.node 30030240240 (.leaf 29972042100) (.leaf 30107837760)) (.node 30432336480 (.leaf 30361050720) .empty)) (.node 30651020400 (.node 30641320710 (.leaf 30612221640) .empty) (.node 30756005280 (.leaf 30728617920) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 31504593120 (.node 31278854880 (.node 31194203040 (.leaf 31019608620) .empty) (.node 31426995600 (.leaf 31310599320) .empty)) (.node 31659788160 (.node 31605013440 (.leaf 31512761280) .empty) (.node 31814983200 (.leaf 31688887230) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 30961410480 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 32197001760 (.node 32008977000 (.node 31998395520 (.leaf 31933661760) .empty) (.node 32125373280 (.leaf 32067175140) .empty)) (.node 32304444480 (.node 32268630240 (.leaf 32232816000) .empty) (.node 32358165840 (.leaf 32340258720) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 32717936160 (.node 32590958400 (.node 32447701440 (.leaf 32411887200) .empty) (.node 32707354680 (.leaf 32649156540) .empty)) (.node 32844913920 (.node 32823750960 (.leaf 32782669920) .empty) (.node 32934021120 (.leaf 32901348480) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 32376072960 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 31892580720 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 33437476800 (.node 33289336080 (.node 33211738560 (.leaf 33056543520) .empty) (.node 33405732360 (.leaf 33366933600) .empty)) (.node 33631678080 (.node 33564454560 (.leaf 33522128640) .empty) (.node 33696723060 (.leaf 33638524920) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 34366001670 (.node 34085731680 (.node 33987713760 (.leaf 33832518720) .empty) (.node 34283995200 (.leaf 34157017440) .empty)) (.node 34480686240 (.node 34453298880 (.leaf 34375701360) .empty) (.node 34686091440 (.leaf 34608493920) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 33754921200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 35074079040 (.node 34918884000 (.node 34876558080 (.leaf 34809334560) .empty) (.node 35035280280 (.leaf 35003535840) .empty)) (.node 35384469120 (.node 35229274080 (.leaf 35151676560) .empty) (.node 35506991520 (.leaf 35413568190) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 35850054240 (.node 35723076480 (.node 35658342720 (.leaf 35617261680) .empty) (.node 35791856100 (.leaf 35733657960) .empty)) (.node 36029125440 (.node 35993311200 (.leaf 35957496960) .empty) (.node 36082846800 (.leaf 36064939680) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 35539664160 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 34744289580 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 33027444450 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 29906997120 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 24055231200 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 21 8 11639628000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (21 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 6052606560 =
      [0, 1396755360, 1396755360, 13036383360, 13036383360, 13967553600, 13967553600, 20951330400, 20951330400, 27935107200, 27935107200, 29331862560, 39109150080, 39109150080, 40971490560, 43299416160, 43299416160, 43765001280, 43765001280, 46558512000, 46558512000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 21 8 6052606560 = 11639628000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 21 8 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 21 8 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 21 8 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 21 8 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 21 8 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 21 8 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 21 8 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 21 8 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 21 8 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 21 8 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 21 8 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 21 8 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 21 8 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 21 8 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 21 8 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 21 8 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 21 8 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 21 8 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 21 8 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 21 8 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 21 8 20 phases = true := by
  decide +kernel

theorem exactSample_21_8 :
    ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((11639628000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 21 8 (by decide) 11639628000 6052606560 phases ?_ phasesBound witnessGap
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
