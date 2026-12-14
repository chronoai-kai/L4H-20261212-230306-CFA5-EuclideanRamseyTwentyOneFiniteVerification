import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 465585120 (.node 155195040 (.node 42325920 (.leaf 0) (.leaf 116396280)) (.node 310390080 (.leaf 232792560) .empty)) (.node 537213600 (.node 523783260 (.leaf 514594080) .empty) (.node 620780160 (.leaf 573027840) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 973496160 (.node 785674890 (.node 761866560 (.leaf 712071360) .empty) (.node 931170240 (.leaf 794233440) .empty)) (.node 1163962800 (.node 1086365280 (.leaf 1047566520) .empty) (.node 1396755360 (.leaf 1241560320) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 698377680 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1693036800 (.node 1504198080 (.node 1468383840 (.leaf 1454953500) .empty) (.node 1629547920 (.leaf 1551950400) .empty)) (.node 1862340480 (.node 1725403680 (.leaf 1716845130) .empty) (.node 1978736760 (.leaf 1904666400) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2483120640 (.node 2386123740 (.node 2327925600 (.leaf 2095133040) .empty) (.node 2471182560 (.leaf 2435368320) .empty)) (.node 2656573920 (.node 2624207040 (.leaf 2560718160) .empty) (.node 2835836640 (.leaf 2793510720) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2017535520 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1445764320 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 3366538560 (.node 3087564480 (.node 3026303280 (.leaf 2948705760) .empty) (.node 3336693360 (.leaf 3259095840) .empty)) (.node 3491888400 (.node 3433690260 (.leaf 3402352800) .empty) (.node 3587744160 (.leaf 3555377280) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 4018734720 (.node 3841077240 (.node 3767006880 (.leaf 3724680960) .empty) (.node 3957473520 (.leaf 3879876000) .empty)) (.node 4267863600 (.node 4190266080 (.leaf 4102968870) .empty) (.node 4297708800 (.leaf 4274917920) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 3669906240 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 4772247480 (.node 4486547520 (.node 4423058640 (.leaf 4364860500) .empty) (.node 4655851200 (.leaf 4601076480) .empty)) (.node 5121436320 (.node 5034139110 (.leaf 4811046240) .empty) (.node 5206088160 (.leaf 5199033840) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 5587021440 (.node 5354228880 (.node 5296030740 (.leaf 5264693280) .empty) (.node 5532246720 (.leaf 5417717760) .empty)) (.node 5742216480 (.node 5703417720 (.leaf 5660534880) .empty) (.node 6052606560 (.leaf 5965309350) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 5228879040 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 4333523040 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 2909907000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 6518191680 (.node 6285399120 (.node 6227200980 (.leaf 6195863520) (.leaf 6231677760)) (.node 6463416960 (.leaf 6348888000) .empty)) (.node 6634587960 (.node 6591705120 (.leaf 6545579040) .empty) (.node 6750984240 (.leaf 6673386720) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 7216569360 (.node 7127033760 (.node 7068428640 (.leaf 6983776800) .empty) (.node 7162848000 (.leaf 7158371220) .empty)) (.node 7332965640 (.node 7294166880 (.leaf 7280058240) .empty) (.node 7476749280 (.leaf 7449361920) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 6896479590 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 8058204000 (.node 7827649830 (.node 7798550760 (.leaf 7682154480) .empty) (.node 7999598880 (.leaf 7914947040) .empty)) (.node 8147739600 (.node 8094018240 (.leaf 8089541460) .empty) (.node 8225337120 (.leaf 8211228480) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 8719139520 (.node 8407919520 (.node 8380532160 (.leaf 8264135880) .empty) (.node 8613324720 (.leaf 8496928440) .empty)) (.node 8930769120 (.node 8846117280 (.leaf 8768519760) .empty) (.node 9020711700 (.leaf 8989374240) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 8233505280 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 7565758200 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 9339089760 (.node 9164675520 (.node 9156507360 (.leaf 9078909840) .empty) (.node 9311702400 (.leaf 9195306120) .empty)) (.node 9544494960 (.node 9428098680 (.leaf 9421251840) .empty) (.node 9699690000 (.leaf 9650309760) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 10087677600 (.node 9956358720 (.node 9951881940 (.leaf 9861939360) .empty) (.node 10010080080 (.leaf 9992172960) .empty)) (.node 10242872640 (.node 10213773570 (.leaf 10126476360) .empty) (.node 10359268920 (.leaf 10352422080) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 9777287520 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 10883052180 (.node 10708457760 (.node 10630860240 (.leaf 10581480000) .empty) (.node 10806475680 (.leaf 10793109600) .empty)) (.node 10941250320 (.node 10923343200 (.leaf 10887528960) .empty) (.node 11057646600 (.leaf 11018847840) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 11639628000 (.node 11406835440 (.node 11283592320 (.leaf 11174042880) .empty) (.node 11512650240 (.leaf 11484432960) .empty)) (.node 11814222420 (.node 11737645920 (.leaf 11724279840) .empty) (.node 11854513440 (.leaf 11818699200) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 11144943810 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 10475665200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 9025188480 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 6137258400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 12415603200 (.node 12214762560 (.node 12076114050 (.leaf 11988816840) (.leaf 12105213120)) (.node 12338005680 (.leaf 12296924640) .empty)) (.node 12655450080 (.node 12570798240 (.leaf 12443820480) .empty) (.node 12725993280 (.leaf 12687194520) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 13036383360 (.node 12881188320 (.node 12785683680 (.leaf 12749869440) .empty) (.node 13007284290 (.leaf 12919987080) .empty)) (.node 13269175920 (.node 13228094880 (.leaf 13163361120) .empty) (.node 13374990720 (.leaf 13346773440) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 12745392660 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 13812358560 (.node 13676562900 (.node 13657163520 (.leaf 13501968480) .empty) (.node 13752668160 (.leaf 13716853920) .empty)) (.node 13967553600 (.node 13938454530 (.leaf 13851157320) .empty) (.node 14159265120 (.leaf 14094531360) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 14648024160 (.node 14433138720 (.node 14310616320 (.leaf 14306160960) .empty) (.node 14607733140 (.leaf 14588333760) .empty)) (.node 14782327560 (.node 14743528800 (.leaf 14683838400) .empty) (.node 15025701600 (.leaf 14898723840) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 14200346160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 13379446080 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 30621175200 (.node 30432336480 (.node 30408528150 (.leaf 15131516400) .empty) (.node 30495825360 (.leaf 30482131680) .empty)) (.node 30728617920 (.node 30670419780 (.leaf 30656989440) .empty) (.node 30940247520 (.leaf 30883812960) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 31390238880 (.node 31151877120 (.node 31077806760 (.leaf 31039008000) .empty) (.node 31339698390 (.leaf 31194203040) .empty)) (.node 31552345440 (.node 31426995600 (.leaf 31413301920) .empty) (.node 31601590020 (.leaf 31588159680) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 30961410480 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 32008977000 (.node 31871417760 (.node 31814983200 (.leaf 31776184440) .empty) (.node 31970178240 (.leaf 31892580720) .empty)) (.node 32241769560 (.node 32125373280 (.leaf 32083047360) .empty) (.node 32321409120 (.leaf 32270868630) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 32590958400 (.node 32519329920 (.node 32426634240 (.leaf 32358165840) .empty) (.node 32555144160 (.leaf 32532760260) .empty)) (.node 32802588000 (.node 32746153440 (.leaf 32707354680) .empty) (.node 32901348480 (.leaf 32823750960) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 32344472160 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 31659788160 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 15090435360 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 33463930500 (.node 33289336080 (.node 33056543520 (.leaf 33014217600) (.leaf 33211738560)) (.node 33450500160 (.leaf 33357804480) .empty)) (.node 33638524920 (.node 33522128640 (.leaf 33486314400) .empty) (.node 33733758240 (.leaf 33677323680) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 34142908800 (.node 33945387840 (.node 33871317480 (.leaf 33832518720) .empty) (.node 33987713760 (.leaf 33963209280) .empty)) (.node 34381670400 (.node 34288974720 (.leaf 34220506320) .empty) (.node 34417484640 (.leaf 34395100740) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 33754921200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 34802487720 (.node 34656992370 (.node 34608493920 (.leaf 34569695160) .empty) (.node 34686091440 (.leaf 34664928480) .empty)) (.node 34918884000 (.node 34894379520 (.leaf 34876558080) .empty) (.node 35151676560 (.leaf 35074079040) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 35500865400 (.node 35326270980 (.node 35312840640 (.leaf 35302307040) .empty) (.node 35384469120 (.leaf 35348654880) .empty)) (.node 35596098720 (.node 35588162610 (.leaf 35539664160) .empty) (.node 35850054240 (.leaf 35617261680) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 35220144960 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 34453298880 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 36432035640 (.node 36257441220 (.node 36233477280 (.leaf 36082846800) .empty) (.node 36315639360 (.leaf 36279825120) .empty)) (.node 36527268960 (.node 36519332850 (.leaf 36470834400) .empty) (.node 36548431920 (.leaf 36536179680) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 37210995360 (.node 37130413320 (.node 37014017040 (.leaf 36858822000) .empty) (.node 37188611460 (.leaf 37164647520) .empty)) (.node 37402004640 (.node 37363205880 (.leaf 37246809600) .empty) (.node 37458439200 (.leaf 37450503090) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 36781224480 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 38119781700 (.node 37789992240 (.node 37712394720 (.leaf 37479602160) .empty) (.node 38095817760 (.leaf 37945187280) .empty)) (.node 38294376120 (.node 38177979840 (.leaf 38142165600) .empty) (.node 38381673330 (.leaf 38333174880) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 39109150080 (.node 38876357520 (.node 38643564960 (.leaf 38410772400) .empty) (.node 39073335840 (.leaf 39050951940) .empty)) (.node 39320779680 (.node 39264345120 (.leaf 39225546360) .empty) (.node 39574735200 (.leaf 39341942640) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 38389609440 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 37467349920 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 35927651760 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 32940147240 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 11950018080 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 21 2 10681070400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (21 * maximumGapScale : ℕ) 21
      (2 * (maximumGapScale / 10) : ℕ) 12296924640 =
      [0, 3943779840, 4108104000, 5888282400, 7230263040, 7805397600, 7805397600, 18486468000, 18897278400, 22430247840, 24648624000, 26017992000, 26264478240, 29824835040, 29906997120, 36123927840, 37767169440, 38260141920, 41135814720, 47161033920, 47489682240] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 21 2 12296924640 = 10681070400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 21 2 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 21 2 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 21 2 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 21 2 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 21 2 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 21 2 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 21 2 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 21 2 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 21 2 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 21 2 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 21 2 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 21 2 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 21 2 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 21 2 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 21 2 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 21 2 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 21 2 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 21 2 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 21 2 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 21 2 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 21 2 20 phases = true := by
  decide +kernel

theorem exactSample_21_2 :
    ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((10681070400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 21 2 (by decide) 10681070400 12296924640 phases ?_ phasesBound witnessGap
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
