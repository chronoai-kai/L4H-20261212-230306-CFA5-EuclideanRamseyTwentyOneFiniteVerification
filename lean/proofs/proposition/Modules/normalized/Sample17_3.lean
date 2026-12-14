import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 199536480 (.node 116396280 (.node 53721360 (.leaf 25865840) (.leaf 77597520)) (.node 133024320 (.leaf 129329200) (.leaf 166280400))) (.node 336255920 (.node 304421040 (.leaf 232792560) (.leaf 317444400)) (.node 529074000 (.leaf 465585120) (.leaf 543182640))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 897914160 (.node 764889840 (.node 620780160 (.leaf 555120720) (.leaf 698377680)) (.node 831402000 (.leaf 805820400) (.leaf 872972100))) (.node 1112231120 (.node 964426320 (.leaf 931170240) (.leaf 1008767760)) (.node 1125164040 (.leaf 1121636880) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 552882330 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1529779680 (.node 1333266480 (.node 1310989680 (.leaf 1193061870) (.leaf 1319157840)) (.node 1513151640 (.leaf 1422621200) (.leaf 1526084560))) (.node 1701176400 (.node 1596291840 (.leaf 1563035760) (.leaf 1629547920)) (.node 1733011280 (.leaf 1714199760) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2202575760 (.node 1951876080 (.node 1939938000 (.leaf 1925829360) (.leaf 1949637690)) (.node 2017535520 (.leaf 1997115120) (.leaf 2095133040))) (.node 2294669520 (.node 2228157360 (.leaf 2224462240) (.leaf 2269727460)) (.node 2386123740 (.leaf 2361181680) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1862340480 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1163962800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 2730021840 (.node 2521919400 (.node 2508986480 (.leaf 2453275440) (.leaf 2518392240)) (.node 2638315680 (.leaf 2560718160) (.leaf 2715913200))) (.node 2922839920 (.node 2819376560 (.leaf 2793510720) (.leaf 2909907000)) (.node 2993047200 (.leaf 2959791120) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 3348631440 (.node 3259095840 (.node 3110955120 (.leaf 3097931760) (.leaf 3129766640)) (.node 3336693360 (.leaf 3322584720) (.leaf 3346393050))) (.node 3530687160 (.node 3414290880 (.leaf 3393870480) (.leaf 3491888400)) (.node 3621217600 (.leaf 3599331120) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 3026303280 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 3850030800 (.node 3757937040 (.node 3666482820 (.leaf 3647083440) (.leaf 3691424880)) (.node 3802278480 (.leaf 3782879100) (.leaf 3841077240))) (.node 4035071040 (.node 3918674760 (.leaf 3915147600) (.leaf 3957473520)) (.node 4112668560 (.leaf 4079995920) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 4526522000 (.node 4356546480 (.node 4306662360 (.leaf 4190266080) (.leaf 4319595280)) (.node 4423058640 (.leaf 4389802560) (.leaf 4456314720))) (.node 4733448720 (.node 4655851200 (.leaf 4539454920) (.leaf 4719340080)) (.node 4745386800 (.leaf 4743148410) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 4126777200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 3624912720 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 2405523120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 5063238180 (.node 4996086480 (.node 4927442520 (.leaf 4888643760) (.leaf 4930969680)) (.node 5021668080 (.leaf 5017972960) (.leaf 5043838800))) (.node 5199033840 (.node 5154692400 (.leaf 5088180240) (.leaf 5179634460)) (.node 5246786160 (.leaf 5221204560) (.leaf 5311902960))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 5587021440 (.node 5497485840 (.node 5431826400 (.leaf 5354228880) (.leaf 5476751280)) (.node 5509423920 (.leaf 5499724230) (.leaf 5523532560))) (.node 5819814000 (.node 5716350640 (.leaf 5703417720) (.leaf 5786557920)) (.node 11725393680 (.leaf 11717225520) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 5315430120 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 12105213120 (.node 11914746480 (.node 11872420560 (.leaf 11843321490) (.leaf 11911219320)) (.node 12027615600 (.leaf 11924152240) (.leaf 12071957040))) (.node 12204981360 (.node 12138469200 (.leaf 12126376080) (.leaf 12163411260)) (.node 12271493520 (.leaf 12230562960) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 12731962320 (.node 12481262640 (.node 12411519120 (.leaf 12338005680) (.leaf 12415603200)) (.node 12570798240 (.leaf 12507309360) (.leaf 12718938960))) (.node 12903359040 (.node 12836846880 (.leaf 12803590800) (.leaf 12870102960)) (.node 12919987080 (.leaf 12907054160) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 12279807540 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 11756024280 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 13307974680 (.node 13113980880 (.node 12982662000 (.leaf 12958785840) (.leaf 13036383360)) (.node 13240076850 (.leaf 13217444240) (.leaf 13269175920))) (.node 13501968480 (.node 13320907600 (.leaf 13311501840) (.leaf 13424370960)) (.node 13527834320 (.leaf 13523131440) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 13878018000 (.node 13676562900 (.node 13601736720 (.leaf 13560166620) (.leaf 13668248880)) (.node 13808274480 (.leaf 13734761040) (.leaf 13812358560))) (.node 14128717680 (.node 13967553600 (.leaf 13904064720) (.leaf 14115694320)) (.node 14266858320 (.leaf 14200346160) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 13535224560 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 14510736240 (.node 14355541200 (.node 14316742440 (.leaf 14303809520) (.leaf 14333370480)) (.node 14433138720 (.leaf 14379417360) (.leaf 14494399920))) (.node 14665931280 (.node 14630117040 (.leaf 14614199600) (.leaf 14636832210)) (.node 14708257200 (.leaf 14704730040) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 15065004240 (.node 14924589680 (.node 14898723840 (.leaf 14821126320) (.leaf 14919886800)) (.node 14956921980 (.leaf 14931979920) (.leaf 14998492080))) (.node 15274773360 (.node 15131516400 (.leaf 15073318260) (.leaf 15209113920)) (.node 15393408030 (.leaf 15364308960) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 14717662960 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 14300114400 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 12936615120 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 4811046240 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 15724079280 (.node 15663613680 (.node 15525473040 (.leaf 15512449680) (.leaf 15597101520)) (.node 15700564880 (.leaf 15696869760) (.leaf 15713497800))) (.node 15776172720 (.node 15752296560 (.leaf 15730125840) (.leaf 15763381920)) (.node 15891155280 (.leaf 15829894080) (.leaf 15907491600))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 16316642160 (.node 16105012560 (.node 16033587570 (.leaf 16026872400) (.leaf 16062686640)) (.node 16217881680 (.leaf 16114418320) (.leaf 16295479200))) (.node 16395247440 (.node 16328735280 (.leaf 16321345040) (.leaf 16353677340)) (.node 16470073620 (.leaf 16461759600) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 16010954960 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 16909205040 (.node 16761064320 (.node 16605869280 (.leaf 16577280720) (.leaf 16722265560)) (.node 16812796000 (.leaf 16790163390) (.leaf 16838661840))) (.node 17110253160 (.node 16993856880 (.leaf 16922228400) (.leaf 17093625120)) (.node 17126881200 (.leaf 17120834640) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 17511173680 (.node 17304246960 (.node 17172928080 (.leaf 17160137280) (.leaf 17226649440)) (.node 17459442000 (.leaf 17423627760) (.leaf 17501767920))) (.node 17713397520 (.node 17674327440 (.leaf 17614637040) (.leaf 17692234560)) (.node 17725490640 (.leaf 17718100400) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 17149051920 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 16528271760 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 18186918750 (.node 17925027120 (.node 17858514960 (.leaf 17792002800) (.leaf 17866828980)) (.node 18002624640 (.leaf 17974036080) (.leaf 18119020920))) (.node 18318983760 (.node 18235417200 (.leaf 18209551360) (.leaf 18305960400)) (.node 18490380480 (.leaf 18390612240) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 18660161520 (.node 18556892640 (.node 18523636560 (.leaf 18517590000) (.leaf 18545807280)) (.node 18590148720 (.leaf 18569683440) (.leaf 18623404800))) (.node 18907929040 (.node 18820383120 (.leaf 18701002320) (.leaf 18856197360)) (.node 19071082800 (.leaf 19011392400) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 18507008520 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 19399380000 (.node 19188758160 (.node 19114855760 (.leaf 19110152880) (.leaf 19147188060)) (.node 19263584340 (.leaf 19255270320) (.leaf 19321782480))) (.node 19632172560 (.node 19515776280 (.leaf 19476977520) (.leaf 19583674110)) (.node 19702715760 (.leaf 19670971320) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 20020160160 (.node 19920391920 (.node 19903763880 (.leaf 19813233440) (.leaf 19914345360)) (.node 19966438800 (.leaf 19953648000) (.leaf 19986904080))) (.node 20252952720 (.node 20097757680 (.leaf 20056916880) (.leaf 20217138480)) (.node 20340249930 (.leaf 20304684400) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 19787367600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 19088989920 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 17750432700 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 20718537840 (.node 20511611120 (.node 20485745280 (.leaf 20467838160) (.leaf 20506908240)) (.node 20652025680 (.leaf 20585513520) (.leaf 20660339700))) (.node 20912531640 (.node 20796135360 (.leaf 20743042320) (.leaf 20873732880)) (.node 21028927920 (.leaf 20980429470) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 21383659440 (.node 21311100720 (.node 21209988800 (.leaf 21184122960) (.leaf 21300519240)) (.node 21350403360 (.leaf 21317147280) (.leaf 21363194160))) (.node 21649708080 (.node 21494513040 (.leaf 21416915520) (.leaf 21613893840)) (.node 21737005290 (.leaf 21701439760) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 21099471120 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 22057095060 (.node 21908366480 (.node 21882500640 (.leaf 21864593520) (.leaf 21903663600)) (.node 22011829840 (.leaf 21982268880) (.leaf 22048781040))) (.node 22181805360 (.node 22139797680 (.leaf 22115293200) (.leaf 22173491340)) (.node 22270488240 (.leaf 22192890720) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 22780414800 (.node 22606744160 (.node 22425683280 (.leaf 22322219920) (.leaf 22580878320)) (.node 22707856080 (.leaf 22697274600) (.leaf 22747158720))) (.node 22919485680 (.node 22825923120 (.leaf 22813670880) (.leaf 22891268400)) (.node 23046463440 (.leaf 23010649200) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 22309287000 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 21804903120 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 23379024240 (.node 23279256000 (.node 23201658480 (.leaf 23133760650) (.leaf 23261348880)) (.node 23305121840 (.leaf 23300418960) (.leaf 23318054760))) (.node 23512048560 (.node 23445536400 (.leaf 23408585200) (.leaf 23453850420)) (.node 23578560720 (.leaf 23570246700) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 24104611440 (.node 23762748240 (.node 23706042360 (.leaf 23667243600) (.leaf 23718975280)) (.node 23977633680 (.leaf 23822438640) (.leaf 24094029960))) (.node 24222678480 (.node 24177170160 (.leaf 24143914080) (.leaf 24210426240)) (.node 24288023760 (.leaf 24243682320) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 23628444840 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 24676011360 (.node 24494950480 (.node 24407404560 (.leaf 24326822520) (.leaf 24443218800)) (.node 24598413840 (.leaf 24530516010) (.leaf 24658104240))) (.node 24753608880 (.node 24701877200 (.leaf 24697174320) (.leaf 24714810120)) (.node 24842291760 (.leaf 24805340560) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 25219194000 (.node 25063998960 (.node 24967002060 (.leaf 24908803920) (.leaf 24975316080)) (.node 25115730640 (.leaf 25102797720) (.leaf 25159503600))) (.node 25501366800 (.node 25374389040 (.leaf 25287091830) (.leaf 25490785320)) (.node 25607181600 (.leaf 25573925520) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 24850605780 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 24316241040 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 23098195120 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 20408147760 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 15416040640 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 17 3 8328800480) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (17 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 23408585200 =
      [0, 724243520, 2638315680, 4397192800, 5483558080, 6207801600, 9777287520, 10294604320, 12674261600, 12984651680, 13915821920, 14174480320, 14277943680, 15467772320, 15467772320, 23796572800, 25141596480, 29538789280, 32280568320, 33418665280, 39367808480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 17 3 23408585200 = 8328800480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 17 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 17 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 17 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 17 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 17 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 17 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 17 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 17 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 17 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 17 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 17 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 17 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 17 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 17 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 17 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 17 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 17 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 17 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 17 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 17 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 17 3 20 phases = true := by
  decide +kernel

theorem exactSample_17_3 :
    ramseyMaxGap ((17 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((8328800480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 17 3 (by decide) 8328800480 23408585200 phases ?_ phasesBound witnessGap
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
