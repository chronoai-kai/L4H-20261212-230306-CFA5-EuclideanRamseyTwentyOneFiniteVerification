import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 196978320 (.node 116396280 (.node 41081040 (.leaf 0) .empty) (.node 166280400 (.leaf 161164080) .empty)) (.node 290990700 (.node 232792560 (.leaf 203693490) .empty) (.node 317444400 (.leaf 299304720) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 506666160 (.node 411863760 (.node 407386980 (.leaf 399072960) .empty) (.node 465585120 (.leaf 432329040) .empty)) (.node 626749200 (.node 624864240 (.leaf 581981400) .empty) (.leaf 631865520)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 359770320 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 864658080 (.node 783029520 (.node 764889840 (.leaf 756575820) .empty) (.node 825355440 (.leaf 807927120) .empty)) (.node 877448880 (.node 872972100 (.leaf 867681360) .empty) (.node 931170240 (.leaf 897914160) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 1163962800 (.node 1090449360 (.node 1047566520 (.leaf 972251280) .empty) (.node 1097450640 (.leaf 1092334320) .empty)) (.node 1273512240 (.node 1248614640 (.leaf 1230474960) .empty) (.leaf 1290940560)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 960269310 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 698377680 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 1396755360 (.node 1338557220 (.node 1333266480 (.leaf 1330243200) .empty) (.node 1363499280 (.leaf 1343034000) .empty)) (.node 1513151640 (.node 1430011440 (.leaf 1425854430) .empty) (.node 1563035760 (.leaf 1557919440) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 1795828320 (.node 1756525680 (.node 1739097360 (.leaf 1727565840) .empty) (.node 1772804880 (.leaf 1762572240) .empty)) (.node 1808619120 (.node 1804142340 (.leaf 1798851600) .empty) (.leaf 1862340480)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 1629547920 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 2095133040 (.node 2023504560 (.node 1978736760 (.leaf 1895596560) .empty) (.node 2040358320 (.leaf 2028620880) .empty)) (.node 2211529320 (.node 2204682480 (.leaf 2193150960) .empty) (.leaf 2222110800)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 2357024670 (.node 2264436720 (.node 2261413440 (.leaf 2238390000) .empty) (.node 2327925600 (.leaf 2269727460) .empty)) (.node 2489089680 (.node 2444321880 (.leaf 2361181680) .empty) (.leaf 2494206000)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 2228157360 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 1891439550 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 1296987120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 2726998560 (.node 2687695920 (.node 2677114440 (.leaf 2560718160) .empty) (.node 2703975120 (.leaf 2693742480) .empty)) (.node 2772347760 (.node 2735312580 (.leaf 2730021840) .empty) (.node 2822609790 (.leaf 2793510720) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 2971528560 (.node 2926535040 (.node 2909907000 (.leaf 2830267440) .empty) (.node 2959791120 (.leaf 2954674800) .empty)) (.node 3153281040 (.node 3142699560 (.leaf 3026303280) .empty) (.leaf 3159327600)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 2826766800 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 3292351920 (.node 3237932880 (.node 3200897700 (.leaf 3195606960) .empty) (.node 3272789520 (.leaf 3259095840) .empty)) (.node 3384445680 (.node 3375492120 (.leaf 3295852560) .empty) (.leaf 3392120160)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 3624912720 (.node 3491888400 (.node 3437113680 (.leaf 3425376240) .empty) (.node 3608284680 (.leaf 3579185610) .empty)) (.node 3666482820 (.node 3661192080 (.leaf 3635145360) .empty) (.leaf 3703518000)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 3420259920 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 3169560240 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 3890961360 (.node 3841077240 (.node 3757937040 (.leaf 3738374640) .empty) (.node 3857705280 (.leaf 3850030800) .empty)) (.node 4044770730 (.node 3957473520 (.leaf 3932969040) .empty) (.node 4090497840 (.leaf 4073869800) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 4223522160 (.node 4169103120 (.node 4132067940 (.leaf 4126777200) .empty) (.node 4203959760 (.leaf 4190266080) .empty)) (.node 4315615920 (.node 4306662360 (.leaf 4290034320) .empty) (.leaf 4323290400)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 4100730480 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 4556082960 (.node 4505220720 (.node 4423058640 (.leaf 4398554160) .empty) (.node 4539454920 (.leaf 4510355850) .empty)) (.node 4597653060 (.node 4592362320 (.leaf 4566315600) .empty) (.leaf 4634688240)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 4788875520 (.node 4755619440 (.node 4677014160 (.leaf 4669544880) .empty) (.node 4781201040 (.leaf 4772247480) .empty)) (.node 4975940970 (.node 4970805840 (.leaf 4888643760) .empty) (.leaf 4996086480)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 4655851200 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 4356546480 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 3724680960 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 2505943440 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 5100273360 (.node 5035670640 (.node 5031900720 (.leaf 5021668080) .empty) (.node 5063238180 (.leaf 5057947440) .empty)) (.node 5221204560 (.node 5142599280 (.leaf 5121436320) .empty) (.node 5254460640 (.leaf 5246786160) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 5501255760 (.node 5461671600 (.node 5441526090 (.leaf 5436390960) .empty) (.node 5487253200 (.leaf 5470625160) .empty)) (.node 5587021440 (.node 5565858480 (.leaf 5528823300) .empty) (.leaf 5608184400)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 5354228880 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 5819814000 (.node 5712371280 (.node 5703417720 (.leaf 5686789680) .empty) (.node 5737651920 (.leaf 5720045760) .empty)) (.node 11693349360 (.node 11672884080 (.leaf 11651880240) .empty) (.node 11745442800 (.leaf 11706140160) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 11905676640 (.node 11872420560 (.node 11814222420 (.leaf 11805908400) .empty) (.node 11901519630 (.leaf 11899807920) .empty)) (.node 11988816840 (.node 11938932720 (.leaf 11908234800) .empty) (.leaf 12064132080)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 11787768720 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 5645219580 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 12271493520 (.node 12158934480 (.node 12138469200 (.leaf 12117465360) .empty) (.node 12253353840 (.leaf 12211027920) .empty)) (.node 12338005680 (.node 12295679760 (.leaf 12279807540) .empty) (.node 12367104750 (.leaf 12365393040) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 12624519600 (.node 12454401960 (.node 12404517840 (.leaf 12373819920) .empty) (.node 12604054320 (.leaf 12570798240) .empty)) (.node 12718938960 (.node 12687194520 (.leaf 12676613040) .empty) (.leaf 12737078640)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 12371261760 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 12836846880 (.node 12803590800 (.node 12761264880 (.leaf 12754581840) .empty) (.node 12832689870 (.leaf 12830978160) .empty)) (.node 12919987080 (.node 12870102960 (.leaf 12839405040) .empty) (.leaf 13036383360)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 13202663760 (.node 13132239120 (.node 13090104720 (.leaf 13069639440) .empty) (.node 13184524080 (.leaf 13152779640) .empty)) (.node 13226850000 (.node 13220166960 (.leaf 13210977780) .empty) (.leaf 13269175920)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 13054290480 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 12745392660 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 12105213120 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 13402200240 (.node 13304990160 (.node 13302432000 (.leaf 13298274990) .empty) (.node 13385572200 (.leaf 13335688080) .empty)) (.node 13535224560 (.node 13519875600 (.leaf 13501968480) .empty) (.node 13618364760 (.leaf 13597824240) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 13851157320 (.node 13734761040 (.node 13692435120 (.leaf 13676562900) .empty) (.node 13770575280 (.leaf 13768017120) .empty)) (.node 13967553600 (.node 13867785360 (.leaf 13857283440) .empty) (.leaf 13985460720)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 13650109200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 14158020240 (.node 14083949880 (.node 14063409360 (.leaf 14054850810) .empty) (.node 14142148020 (.leaf 14115694320) .empty)) (.node 14236160400 (.node 14233602240 (.leaf 14200346160) .empty) (.leaf 14316742440)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 14520435930 (.node 14433138720 (.node 14364670320 (.leaf 14333370480) .empty) (.node 14466394800 (.leaf 14451045840) .empty)) (.node 14581279440 (.node 14549535000 (.leaf 14528994480) .empty) (.leaf 14607733140)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 14322868560 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 14000809680 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 14830255440 (.node 14701745520 (.node 14699187360 (.leaf 14665931280) .empty) (.node 14798955600 (.leaf 14782327560) .empty)) (.node 14931979920 (.node 14916630960 (.leaf 14898723840) .empty) (.node 14986021050 (.leaf 14959985040) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 15295840560 (.node 15131516400 (.node 15089190480 (.leaf 15073318260) .empty) (.node 15264540720 (.leaf 15247912680) .empty)) (.node 15397565040 (.node 15382216080 (.leaf 15364308960) .empty) (.leaf 15425570160)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 15015120120 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 15761425680 (.node 15554775600 (.node 15538903380 (.leaf 15480705240) .empty) (.node 15730125840 (.leaf 15597101520) .empty)) (.node 15863150160 (.node 15847801200 (.leaf 15829894080) .empty) (.leaf 15917191290)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 16179082920 (.node 16062686640 (.node 16020360720 (.leaf 16004488500) .empty) (.node 16120884780 (.leaf 16105012560) .empty)) (.node 16277572080 (.node 16262223120 (.leaf 16195710960) .empty) (.leaf 16295479200)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 15946290360 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 15451606170 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 14623605360 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 13296563280 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 5005040040 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 9 1 4655851200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (9 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 4888643760 =
      [0, 0, 0, 1862340480, 1862340480, 4190266080, 4190266080, 4190266080, 8846117280, 8846117280, 10242872640, 11639628000, 11639628000, 11639628000, 11639628000, 12570798240, 15829894080, 17226649440, 17226649440, 18623404800, 18623404800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 9 1 4888643760 = 4655851200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 9 1 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 9 1 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 9 1 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 9 1 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 9 1 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 9 1 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 9 1 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 9 1 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 9 1 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 9 1 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 9 1 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 9 1 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 9 1 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 9 1 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 9 1 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 9 1 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 9 1 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 9 1 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 9 1 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 9 1 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 9 1 20 phases = true := by
  decide +kernel

theorem exactSample_9_1 :
    ramseyMaxGap ((9 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((4655851200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 9 1 (by decide) 4655851200 4888643760 phases ?_ phasesBound witnessGap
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
