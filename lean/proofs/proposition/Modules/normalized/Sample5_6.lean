import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 77597520 (.node 58198140 (.node 33256080 (.leaf 0) (.leaf 54774720)) (.node 73513440 (.leaf 66512160) .empty)) (.node 133024320 (.node 107442720 (.leaf 99768240) (.leaf 109549440)) (.node 164324160 (.leaf 155195040) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 219098880 (.node 206926720 (.node 199536480 (.leaf 193993800) (.leaf 203693490)) (.node 214885440 (.leaf 211629600) .empty)) (.node 296281440 (.node 266048640 (.leaf 232792560) (.leaf 290990700)) (.node 320089770 (.leaf 310390080) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 174594420 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 413853440 (.node 380933280 (.node 349188840 (.leaf 332560800) (.leaf 362121760)) (.node 407386980 (.leaf 399072960) .empty)) (.node 436486050 (.node 426786360 (.leaf 416576160) (.leaf 429770880)) (.node 507911040 (.leaf 465585120) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 592562880 (.node 552882330 (.node 537213600 (.leaf 532097280) (.leaf 543182640)) (.node 581981400 (.leaf 565353360) .empty)) (.node 631865520 (.node 620780160 (.leaf 598609440) .empty) (.node 659578920 (.leaf 644656320) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 517316800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 322328160 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 731633760 (.node 686125440 (.node 672511840 (.leaf 669278610) (.leaf 677214720)) (.node 724243520 (.leaf 698377680) .empty)) (.node 787913280 (.node 761866560 (.leaf 739458720) (.leaf 775975200)) (.node 814773960 (.leaf 794233440) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 931170240 (.node 888844320 (.node 864658080 (.leaf 849008160) (.leaf 879438560)) (.node 903782880 (.leaf 895356000) .empty)) (.node 1002798720 (.node 973496160 (.leaf 957036080) .empty) (.node 1029188160 (.leaf 1008767760) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 827706880 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 1130706720 (.node 1086365280 (.node 1058148000 (.leaf 1047566520) (.leaf 1064194560)) (.node 1110241440 (.leaf 1097450640) .empty)) (.node 2386123740 (.node 2366724360 (.leaf 1163962800) (.leaf 2379657280)) (.node 2405523120 (.leaf 2394437760) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 2527462080 (.node 2497229280 (.node 2457254800 (.leaf 2435368320) (.leaf 2483120640)) (.node 2523961440 (.leaf 2502520020) .empty)) (.node 2578625280 (.node 2560718160 (.leaf 2534852320) .empty) (.node 2593974240 (.leaf 2586584000) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 2412577440 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 1034633600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 665121600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 2715913200 (.node 2664181520 (.node 2624207040 (.leaf 2618916300) (.leaf 2638315680)) (.node 2708858880 (.leaf 2686068000) .empty)) (.node 2754711960 (.node 2735312580 (.leaf 2726998560) (.leaf 2741779040)) (.node 2793510720 (.leaf 2760254640) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 2893278960 (.node 2867024160 (.node 2851708860 (.leaf 2848285440) (.leaf 2860022880)) (.node 2878162560 (.leaf 2871108240) .empty)) (.node 2909907000 (.node 2900953440 (.leaf 2896974080) (.leaf 2903060160)) (.node 2948705760 (.leaf 2926535040) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 2826766800 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 3059559360 (.node 3005140320 (.node 2987504520 (.leaf 2968105140) (.leaf 3000437440)) (.node 3026303280 (.leaf 3008396160) .empty)) (.node 3113600490 (.node 3089792160 (.leaf 3084501420) (.leaf 3103900800)) (.node 3126071520 (.leaf 3115838880) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 3229996770 (.node 3207364160 (.node 3174444000 (.leaf 3142699560) (.leaf 3200897700)) (.node 3223281600 (.leaf 3220297080) .empty)) (.node 3317293980 (.node 3310827520 (.leaf 3259095840) .empty) (.node 3330724320 (.leaf 3325608000) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 3136573440 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 2957834880 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 3425376240 (.node 3386073600 (.node 3358864080 (.leaf 3346393050) (.leaf 3375492120)) (.node 3414290880 (.leaf 3392120160) .empty)) (.node 3466022560 (.node 3458632320 (.leaf 3453089640) (.leaf 3462789330)) (.node 3473981280 (.leaf 3470725440) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 3569485920 (.node 3532969440 (.node 3491888400 (.leaf 3479636160) (.leaf 3525144480)) (.node 3555377280 (.leaf 3543620080) .empty)) (.node 3587744160 (.node 3581424000 (.leaf 3579185610) .empty) (.node 3608284680 (.leaf 3591656640) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 3478194720 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 3749185440 (.node 3682355040 (.node 3658168800 (.leaf 3642518880) (.leaf 3672949280)) (.node 3724680960 (.leaf 3688866720) .empty)) (.node 3796309440 (.node 3767006880 (.leaf 3750546800) (.leaf 3791193120)) (.node 3828144320 (.leaf 3802278480) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 3936310560 (.node 3890961360 (.node 3857705280 (.leaf 3851658720) (.leaf 3879876000)) (.node 3924217440 (.leaf 3903752160) .empty)) (.node 4011194880 (.node 3990729600 (.leaf 3957473520) .empty) (.node 4057241760 (.leaf 4035071040) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 3841077240 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 3621217600 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 3336693360 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 2599516920 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 4190266080 (.node 4118637600 (.node 4086802720 (.leaf 4073869800) (.leaf 4092248160)) (.node 4162878720 (.leaf 4147940160) .empty)) (.node 4241997760 (.node 4226080320 (.leaf 4217653440) (.leaf 4232592000)) (.node 4272428160 (.leaf 4256778240) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 4397192800 (.node 4361797440 (.node 4327202880 (.leaf 4306662360) (.leaf 4345461120)) (.node 4389802560 (.leaf 4369337280) .empty)) (.node 4476780000 (.node 4444221600 (.leaf 4423058640) (.leaf 4456314720)) (.node 4500656160 (.leaf 4489570800) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 4293729440 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 4584222720 (.node 4556082960 (.node 4539454920 (.leaf 4528873440) (.leaf 4552387840)) (.node 4578253680 (.leaf 4568553990) .empty)) (.node 4655851200 (.node 4604119520 (.leaf 4589339040) (.leaf 4613525280)) (.node 4691665440 (.leaf 4684950270) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 4788875520 (.node 4740503040 (.node 4707582880 (.leaf 4704860160) (.leaf 4722363360)) (.node 4772247480 (.leaf 4759314560) .empty)) (.node 4811046240 (.node 4801346550 (.leaf 4799108160) .empty) (.node 4830445620 (.leaf 4825154880) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 4694649960 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 4522826880 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 4917742830 (.node 4906550880 (.node 4888643760 (.leaf 4847562720) (.leaf 4902337440)) (.node 4914509600 (.leaf 4909806720) .empty)) (.node 4957112160 (.node 4927442520 (.leaf 4921899840) (.leaf 4946841900)) (.node 4974409440 (.leaf 4966241280) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 5043838800 (.node 5013993600 (.node 5005040040 (.leaf 4994458560) (.leaf 5011886880)) (.node 5034139110 (.leaf 5021668080) .empty)) (.node 5088180240 (.node 5063238180 (.leaf 5054924160) .empty) (.node 5160235080 (.leaf 5121436320) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 4988412000 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 5254460640 (.node 5206088160 (.node 5187948480 (.leaf 5179634460) (.leaf 5199033840)) (.node 5250765520 (.leaf 5237832600) .empty)) (.node 5296030740 (.node 5276631360 (.leaf 5264693280) (.leaf 5290740000)) (.node 5320972800 (.leaf 5317472160) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 5431826400 (.node 5387484960 (.node 5372136000 (.leaf 5354228880) (.leaf 5380094720)) (.node 5412427020 (.leaf 5393027640) .empty)) (.node 5483558080 (.node 5479578720 (.leaf 5453997120) .empty) (.node 5509423920 (.leaf 5502369600) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 5328363040 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 5173168000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 4836912080 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 5620277520 (.node 5548222680 (.node 5532246720 (.leaf 5528823300) (.leaf 5535289760)) (.node 5587021440 (.leaf 5553765360) .empty)) (.node 5664618960 (.node 5645219580 (.leaf 5641796160) (.leaf 5653533600)) (.node 5690484800 (.leaf 5671673280) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 5798651040 (.node 5761615860 (.node 5720045760 (.leaf 5696570880) (.leaf 5742216480)) (.node 5793948160 (.leaf 5781015240) .empty)) (.node 5853070080 (.node 5819814000 (.leaf 5801906880) (.leaf 5845679840)) (.node 5883302880 (.leaf 5878012140) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 5694464160 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 6013807800 (.node 5967954720 (.node 5919582240 (.leaf 5909349600) (.leaf 5930084160)) (.node 6000874880 (.leaf 5994408420) .empty)) (.node 6085862640 (.node 6023507490 (.leaf 6016792320) (.leaf 6052606560)) (.node 6119118720 (.leaf 6110804700) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 6199633440 (.node 6169002840 (.node 6152374800 (.leaf 6139903770) (.leaf 6160049280)) (.node 6185630880 (.leaf 6179584320) .empty)) (.node 6218886960 (.node 6216930720 (.leaf 6207801600) .empty) (.node 6246600360 (.leaf 6227200980) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 6130204080 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 5897411520 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 6326480160 (.node 6267492000 (.node 6259533280 (.leaf 6256300050) (.leaf 6264236160)) (.node 6285399120 (.leaf 6271705440) .empty)) (.node 6372696330 (.node 6348888000 (.leaf 6337130800) (.leaf 6362996640)) (.node 6381254880 (.leaf 6374934720) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 6489092610 (.node 6466460000 (.node 6414728320 (.leaf 6401795400) (.leaf 6451679520)) (.node 6482377440 (.leaf 6479392920) .empty)) (.node 6544057520 (.node 6542696160 (.leaf 6518191680) .empty) (.node 6584703840 (.leaf 6560517600) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 6385167360 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 6684472080 (.node 6645169440 (.node 6621655040 (.leaf 6595789200) (.leaf 6634587960)) (.node 6673386720 (.leaf 6651216000) .empty)) (.node 6750984240 (.node 6717728160 (.leaf 6697262880) (.leaf 6729821280)) (.node 6784240320 (.leaf 6776850080) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 6901614720 (.node 6856799040 (.node 6828581760 (.leaf 6812245440) (.leaf 6850752480)) (.node 6880313440 (.leaf 6867380520) .empty)) (.node 6941450880 (.node 6917264640 (.leaf 6912148320) .empty) (.node 6983776800 (.leaf 6956389440) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 6804705600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 6589820160 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 6252143040 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 5520509280 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 4063288320 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 5 6 2826766800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (5 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 565353360 =
      [0, 332560800, 1030938480, 1596291840, 2860022880, 3159327600, 4522826880, 4921899840, 5753301840, 5853070080, 5986094400, 8812861200, 8812861200, 9012397680, 9078909840, 9311702400, 9677519280, 9810543600, 10309384800, 10841482080, 11007762480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 5 6 565353360 = 2826766800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 5 6 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 5 6 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 5 6 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 5 6 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 5 6 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 5 6 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 5 6 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 5 6 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 5 6 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 5 6 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 5 6 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 5 6 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 5 6 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 5 6 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 5 6 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 5 6 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 5 6 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 5 6 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 5 6 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 5 6 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 5 6 20 phases = true := by
  decide +kernel

theorem exactSample_5_6 :
    ramseyMaxGap ((5 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((2826766800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 5 6 (by decide) 2826766800 565353360 phases ?_ phasesBound witnessGap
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
