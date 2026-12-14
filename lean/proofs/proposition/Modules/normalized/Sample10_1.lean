import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 77597520 (.node 25865840 (.node 12252240 (.leaf 0) (.leaf 17907120)) (.node 63488880 (.leaf 51731680) (.leaf 66512160))) (.node 150630480 (.node 116396280 (.leaf 89535600) (.leaf 123243120)) (.node 174594420 (.leaf 155195040) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 387987600 (.node 310390080 (.node 284524240 (.leaf 275118480) (.leaf 299304720)) (.node 365816880 (.leaf 332560800) .empty)) (.node 491450960 (.node 477837360 (.leaf 465585120) (.leaf 483492240)) (.node 529074000 (.leaf 517316800) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 232792560 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 740703600 (.node 598609440 (.node 581981400 (.leaf 555120720) (.leaf 588828240)) (.node 640179540 (.leaf 620780160) (.leaf 698377680))) (.node 798145920 (.node 764889840 (.leaf 750109360) (.leaf 775975200)) (.node 853572720 (.leaf 831402000) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 1054413360 (.node 994659120 (.node 949077360 (.leaf 931170240) (.leaf 982901920)) (.node 1047566520 (.leaf 1008767760) .empty)) (.node 1206288720 (.node 1086365280 (.leaf 1064194560) (.leaf 1163962800)) (.node 1230474960 (.leaf 1215694480) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 877448880 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 543182640 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 1396755360 (.node 1296987120 (.node 1263731040 (.leaf 1241560320) (.leaf 1280359080)) (.node 1343034000 (.leaf 1319157840) (.leaf 1345023680))) (.node 1492611120 (.node 1460244240 (.leaf 1414662480) (.leaf 1474352880)) (.node 1529779680 (.leaf 1519998480) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 1707145440 (.node 1687746060 (.node 1671873840 (.leaf 1629547920) (.leaf 1681279600)) (.node 1703061360 (.leaf 1696060080) .empty)) (.node 1762572240 (.node 1729316160 (.leaf 1714199760) (.leaf 1745944200)) (.node 1808619120 (.leaf 1784742960) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 1551950400 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 2017535520 (.node 1939938000 (.node 1880247600 (.leaf 1862340480) (.leaf 1925829360)) (.node 1995364800 (.leaf 1958196240) .empty)) (.node 2172730560 (.node 2146864720 (.leaf 2095133040) (.leaf 2153331180)) (.node 2211529320 (.leaf 2179784880) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 2345832720 (.node 2276193920 (.node 2261413440 (.leaf 2250328080) (.leaf 2274204240)) (.node 2327925600 (.leaf 2294669520) .empty)) (.node 2460949920 (.node 2405523120 (.leaf 2391414480) (.leaf 2423781360)) (.node 2483120640 (.leaf 2462700240) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 2228157360 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 1810608800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 1237476240 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 2715913200 (.node 2645370000 (.node 2618916300 (.leaf 2612449840) (.leaf 2638315680)) (.node 2677114440 (.leaf 2668160880) (.leaf 2693742480))) (.node 2793510720 (.node 2739789360 (.leaf 2726998560) (.leaf 2760254640)) (.node 2861979120 (.leaf 2856999600) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 3103900800 (.node 3026303280 (.node 2926535040 (.leaf 2889366480) (.leaf 2928285360)) (.node 3084501420 (.leaf 3078034960) .empty)) (.node 3142699560 (.node 3129766640 (.leaf 3110955120) (.leaf 3133746000)) (.node 3181498320 (.leaf 3159327600) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 2871108240 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 3491888400 (.node 3322584720 (.node 3225839760 (.leaf 3205374480) (.leaf 3259095840)) (.node 3336693360 (.leaf 3327564240) (.leaf 3392120160))) (.node 3595351760 (.node 3569485920 (.leaf 3550086540) (.leaf 3576540240)) (.node 3608284680 (.leaf 3599331120) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 3788169840 (.node 3687924240 (.node 3658168800 (.leaf 3647083440) (.leaf 3670959600)) (.node 3724680960 (.leaf 3691424880) .empty)) (.node 3924217440 (.node 3802278480 (.leaf 3793149360) (.leaf 3830495760)) (.node 3957473520 (.leaf 3931607680) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 3624912720 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 3192583680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 4136544720 (.node 4073869800 (.node 4060936880 (.leaf 4042125360) (.leaf 4064916240)) (.node 4112668560 (.leaf 4090497840) (.leaf 4123753920))) (.node 4231347120 (.node 4157010000 (.leaf 4153509360) (.leaf 4190266080)) (.node 4267863600 (.leaf 4258734480) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 4526522000 (.node 4458872880 (.node 4397192800 (.leaf 4389802560) (.leaf 4423058640)) (.node 4507710480 (.leaf 4500656160) .empty)) (.node 4578253680 (.node 4539454920 (.leaf 4530501360) (.leaf 4556082960)) (.node 4597653060 (.leaf 4589339040) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 4296080880 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 4888643760 (.node 4761666000 (.node 4696932240 (.leaf 4655851200) (.leaf 4733448720)) (.node 4862777920 (.leaf 4855387680) .empty)) (.node 4973295600 (.node 4924458000 (.leaf 4913148240) (.leaf 4966241280)) (.node 4996086480 (.leaf 4992107120) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 5162517360 (.node 5063238180 (.node 5043838800 (.leaf 5021668080) (.leaf 5054924160)) (.node 5121436320 (.leaf 5088180240) .empty)) (.node 5320972800 (.node 5224899680 (.leaf 5199033840) (.leaf 5227251120)) (.node 5378733360 (.leaf 5354228880) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 5005040040 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 4622595120 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 4035071040 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 2560718160 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 5553765360 (.node 5461671600 (.node 5438880720 (.leaf 5431826400) (.leaf 5457692240)) (.node 5509423920 (.leaf 5470625160) (.leaf 5528823300))) (.node 5628102480 (.node 5600715120 (.leaf 5587021440) (.leaf 5620277520)) (.node 5690484800 (.leaf 5664618960) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 5923277360 (.node 5855628240 (.node 5786557920 (.leaf 5716350640) (.leaf 5819814000)) (.node 5904465840 (.leaf 5897411520) .empty)) (.node 5975009040 (.node 5936210280 (.leaf 5927256720) (.leaf 5946791760)) (.node 6019350480 (.leaf 5994408420) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 5692836240 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 6249584880 (.node 6138372240 (.node 6085862640 (.leaf 6066300240) (.leaf 6130204080)) (.node 6158421360 (.leaf 6156069920) (.leaf 6181935760))) (.node 6362996640 (.node 6285399120 (.leaf 6252143040) (.leaf 6321213360)) (.node 6401795400 (.leaf 6388862480) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 6595789200 (.node 6518191680 (.node 6459993540 (.leaf 6440594160) (.leaf 6484935600)) (.node 6551447760 (.leaf 6531885360) .empty)) (.node 6715170000 (.node 6624006480 (.leaf 6603957360) (.leaf 6647520880)) (.node 6750984240 (.leaf 6717728160) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 6412376880 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 6052606560 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 14067321840 (.node 6906179280 (.node 6867380520 (.leaf 6854447600) (.leaf 6877962000)) (.node 6970083120 (.leaf 6950520720) (.leaf 6983776800))) (.node 14148614480 (.node 14122748640 (.leaf 14100577920) (.leaf 14133834000)) (.node 14200346160 (.leaf 14158020240) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 14369649840 (.node 14343603120 (.node 14282508240 (.leaf 14277943680) (.leaf 14316742440)) (.node 14366626560 (.leaf 14355541200) .empty)) (.node 14433138720 (.node 14411975760 (.leaf 14407272880) (.leaf 14415231600)) (.node 14566163040 (.leaf 14532906960) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 14258544300 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 14748093360 (.node 14714940240 (.node 14623605360 (.leaf 14614199600) (.leaf 14665931280)) (.node 14743528800 (.leaf 14724129420) .empty)) (.node 14832211680 (.node 14809188240 (.leaf 14782327560) (.leaf 14821126320)) (.node 14877560880 (.leaf 14872858000) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 15131516400 (.node 15065004240 (.node 14998492080 (.leaf 14898723840) (.leaf 15031748160)) (.node 15089190480 (.leaf 15079784720) .empty)) (.node 15203144880 (.node 15186291120 (.leaf 15180525360) (.leaf 15189714540)) (.node 15213678480 (.leaf 15209113920) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 14880816720 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 14599419120 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 6786798480 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 15545369840 (.node 15338443120 (.node 15286711440 (.leaf 15274773360) (.leaf 15297796800)) (.node 15364308960 (.leaf 15343146000) (.leaf 15530589360))) (.node 15597101520 (.node 15563845440 (.leaf 15554775600) (.leaf 15571235680)) (.node 15668730000 (.leaf 15651876240) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 15829894080 (.node 15763381920 (.node 15740358480 (.leaf 15713497800) (.leaf 15752296560)) (.node 15808731120 (.leaf 15804028240) .empty)) (.node 16010954960 (.node 15940164240 (.leaf 15907491600) (.leaf 15996174480)) (.node 16029430560 (.leaf 16020360720) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 15674699040 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 16228967040 (.node 16140284160 (.node 16117461360 (.leaf 16062686640) (.leaf 16134315120)) (.node 16205943600 (.leaf 16179082920) (.leaf 16217881680))) (.node 16295479200 (.node 16269613360 (.leaf 16237281060) (.leaf 16274316240)) (.node 16405749360 (.leaf 16373076720) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 16599900240 (.node 16528271760 (.node 16495015680 (.leaf 16485945840) (.leaf 16502405920)) (.node 16583046480 (.leaf 16555659120) .empty)) (.node 16683466800 (.node 16644668040 (.leaf 16605869280) (.leaf 16671528720)) (.node 16702866180 (.leaf 16694552160) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 16461759600 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 16036820800 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 17021244240 (.node 16864527680 (.node 16761064320 (.leaf 16739901360) (.leaf 16838661840)) (.node 16960600800 (.leaf 16927344720) (.leaf 16993856880))) (.node 17149051920 (.node 17071454400 (.leaf 17065485360) (.leaf 17110253160)) (.node 17168451300 (.leaf 17165388240) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 17459442000 (.node 17330112800 (.node 17226649440 (.leaf 17205486480) (.leaf 17304246960)) (.node 17426185920 (.leaf 17392929840) .empty)) (.node 17575838280 (.node 17531070480 (.leaf 17486829360) (.leaf 17537039520)) (.node 17630973360 (.leaf 17614637040) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 17200783600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 17891771040 (.node 17769832080 (.node 17671071600 (.leaf 17666368720) (.leaf 17692234560)) (.node 17858514960 (.leaf 17795697920) .empty)) (.node 18002624640 (.node 17952414480 (.leaf 17925027120) (.leaf 17996655600)) (.node 18080222160 (.leaf 18041423400) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 18390612240 (.node 18235417200 (.node 18136656720 (.leaf 18131953840) (.leaf 18157819680)) (.node 18357356160 (.leaf 18324100080) .empty)) (.node 18597538960 (.node 18507008520 (.leaf 18462240720) (.leaf 18545807280)) (.node 18623404800 (.leaf 18602241840) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 18099621540 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 17634036420 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 16735198480 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 15247912680 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 5390043120 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 10 1 5587021440) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (10 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 5587021440 =
      [0, 698377680, 698377680, 3491888400, 3491888400, 4423058640, 4423058640, 4655851200, 4655851200, 10242872640, 10242872640, 11174042880, 12803590800, 13967553600, 13967553600, 15829894080, 15829894080, 17459442000, 19321782480, 19321782480, 20485745280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 10 1 5587021440 = 5587021440 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 10 1 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 10 1 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 10 1 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 10 1 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 10 1 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 10 1 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 10 1 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 10 1 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 10 1 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 10 1 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 10 1 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 10 1 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 10 1 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 10 1 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 10 1 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 10 1 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 10 1 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 10 1 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 10 1 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 10 1 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 10 1 20 phases = true := by
  decide +kernel

theorem exactSample_10_1 :
    ramseyMaxGap ((10 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((5587021440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 10 1 (by decide) 5587021440 5587021440 phases ?_ phasesBound witnessGap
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
