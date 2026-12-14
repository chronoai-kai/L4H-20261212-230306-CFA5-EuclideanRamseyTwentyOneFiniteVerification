import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 166280400 (.node 95855760 (.node 77597520 (.leaf 0) (.leaf 89535600)) (.node 145495350 (.leaf 99768240) .empty)) (.node 349188840 (.node 284524240 (.leaf 232792560) (.leaf 336255920)) (.node 387987600 (.leaf 365816880) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 561440880 (.node 502341840 (.node 447678000 (.leaf 407386980) (.leaf 465585120)) (.node 555120720 (.leaf 543182640) .empty)) (.node 620780160 (.node 569048480 (.leaf 565353360) (.leaf 611080470)) (.node 670990320 (.leaf 631865520) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 399072960 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 913263120 (.node 831402000 (.node 801841040 (.leaf 750109360) (.leaf 814773960)) (.node 872972100 (.leaf 853572720) .empty)) (.node 1020705840 (.node 967926960 (.leaf 931170240) (.leaf 1008767760)) (.node 1034633600 (.leaf 1030938480) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 1280359080 (.node 1163962800 (.node 1097450640 (.leaf 1086365280) (.leaf 1136575440)) (.node 1267426160 (.leaf 1263731040) .empty)) (.node 1338557220 (.node 1319157840 (.leaf 1296987120) .empty) (.node 1474352880 (.leaf 1396755360) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1076665590 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 698377680 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 1629547920 (.node 1563035760 (.node 1500218720 (.leaf 1496523600) (.leaf 1551950400)) (.node 1602160560 (.leaf 1593733680) .empty)) (.node 1762572240 (.node 1733011280 (.leaf 1729316160) (.leaf 1745944200)) (.node 1850088240 (.leaf 1784742960) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 2059318800 (.node 1991669680 (.node 1951876080 (.leaf 1939938000) (.leaf 1962108720)) (.node 2028620880 (.leaf 2017535520) .empty)) (.node 2177295120 (.node 2095133040 (.leaf 2067745680) (.leaf 2153331180)) (.node 2198596400 (.leaf 2194901280) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 1862340480 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 2417461200 (.node 2327925600 (.node 2250328080 (.leaf 2228157360) (.leaf 2315673360)) (.node 2415222810 (.leaf 2405523120) .empty)) (.node 2524903920 (.node 2457254800 (.leaf 2427693840) (.leaf 2483120640)) (.node 2618916300 (.leaf 2560718160) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 2880807930 (.node 2715913200 (.node 2664181520 (.leaf 2660486400) (.leaf 2677114440)) (.node 2871108240 (.leaf 2793510720) .empty)) (.node 2922839920 (.node 2893278960 (.leaf 2883046320) .empty) (.node 2990489040 (.leaf 2948705760) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 2642880240 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 2211529320 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 1486290960 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 3181498320 (.node 3126071520 (.node 3092815440 (.leaf 3084501420) (.leaf 3108465360)) (.node 3142699560 (.leaf 3129766640) .empty)) (.node 3336693360 (.node 3259095840 (.leaf 3197834640) (.leaf 3292351920)) (.node 3358864080 (.leaf 3346393050) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 3591656640 (.node 3558400560 (.node 3491888400 (.leaf 3456074160) (.leaf 3550086540)) (.node 3574050480 (.leaf 3563516880) .empty)) (.node 3663419760 (.node 3608284680 (.leaf 3595351760) (.leaf 3647083440)) (.node 3724680960 (.leaf 3683599920) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 3414290880 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 4023985680 (.node 3921659280 (.node 3824449200 (.leaf 3811978170) (.leaf 3879876000)) (.node 4015671660 (.leaf 3957473520) .empty)) (.node 4112668560 (.node 4057241760 (.leaf 4029102000) (.leaf 4073869800)) (.node 4151467320 (.leaf 4149185040) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 4387244400 (.node 4290034320 (.node 4223522160 (.leaf 4190266080) (.leaf 4277563290)) (.node 4345461120 (.leaf 4306662360) .empty)) (.node 4489570800 (.node 4481256780 (.leaf 4423058640) .empty) (.node 4539454920 (.leaf 4494687120) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 4164400240 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 3757937040 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 4755619440 (.node 4629985360 (.node 4614770160 (.leaf 4578253680) (.leaf 4617052440)) (.node 4689107280 (.leaf 4655851200) .empty)) (.node 4888643760 (.node 4836912080 (.leaf 4811046240) (.leaf 4852829520)) (.node 4946841900 (.leaf 4921899840) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 5095570480 (.node 5043838800 (.node 5005040040 (.leaf 4960272240) (.leaf 5011166160)) (.node 5082637560 (.leaf 5080355280) .empty)) (.node 5189904720 (.node 5154692400 (.leaf 5121436320) .empty) (.node 5276631360 (.leaf 5221204560) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 4955155920 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 5509423920 (.node 5420741040 (.node 5387484960 (.leaf 5354228880) (.leaf 5412427020)) (.node 5470625160 (.leaf 5425857360) .empty)) (.node 5587021440 (.node 5548222680 (.leaf 5533300080) (.leaf 5561155600)) (.node 5620277520 (.leaf 5616120510) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 5886326160 (.node 5819814000 (.node 5742216480 (.leaf 5686789680) (.leaf 5768082320)) (.node 5878012140 (.leaf 5853070080) .empty)) (.node 5975009040 (.node 5893327440 (.leaf 5891442480) .empty) (.node 6013807800 (.leaf 5998885200) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 5655489840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 5302497200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 4545581040 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 3026303280 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 6259533280 (.node 6121074960 (.node 6081705630 (.leaf 6052606560) (.leaf 6085862640)) (.node 6207801600 (.leaf 6130204080) .empty)) (.node 6357027600 (.node 6318655200 (.leaf 6285399120) (.leaf 6343597260)) (.node 6440594160 (.leaf 6358912560) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 6595789200 (.node 6547290750 (.node 6492325840 (.leaf 6479392920) (.leaf 6518191680)) (.node 6586660080 (.leaf 6551447760) .empty)) (.node 6750984240 (.node 6696209520 (.leaf 6673386720) (.leaf 6725118400)) (.node 6809182380 (.leaf 6784240320) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 6464470320 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 6983776800 (.node 6944978040 (.node 6906179280 (.leaf 6867380520) (.leaf 6930055440)) (.node 6957910960 (.leaf 6950520720) .empty)) (.node 7061374320 (.node 7012875870 (.leaf 7009642640) (.leaf 7017032880)) (.node 7161794640 (.leaf 7138971840) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 7410563160 (.node 7274767500 (.node 7241073840 (.leaf 7216569360) (.leaf 7249825440)) (.node 7395640560 (.leaf 7371764400) .empty)) (.node 7449361920 (.node 7423496080 (.leaf 7416105840) .empty) (.node 7478460990 (.leaf 7475227760) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 7190703520 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 6822612720 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 7740352620 (.node 7682154480 (.node 7526959440 (.leaf 7503083280) (.leaf 7627379760)) (.node 7715410560 (.leaf 7706658960) .empty)) (.node 7881690960 (.node 7861225680 (.leaf 7837349520) (.leaf 7876148280)) (.node 7914947040 (.leaf 7889081200) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 16353677340 (.node 8092964880 (.node 7968668400 (.leaf 7948203120) (.leaf 7992544560)) (.node 16313386320 (.leaf 8147739600) .empty)) (.node 16411875480 (.node 16373076720 (.leaf 16361991360) (.leaf 16395247440)) (.node 16476540080 (.leaf 16424808400) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 7940812880 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 16683466800 (.node 16665208560 (.node 16615568970 (.leaf 16594783920) (.leaf 16661296080)) (.node 16675298640 (.leaf 16671528720) .empty)) (.node 16827576480 (.node 16778971440 (.leaf 16761064320) (.leaf 16819262460)) (.node 16860832560 (.leaf 16838661840) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 17110253160 (.node 16993856880 (.node 16942125200 (.leaf 16890393520) (.leaf 16955058120)) (.node 17081154090 (.leaf 17060369040) .empty)) (.node 17149051920 (.node 17140883760 (.leaf 17130793680) .empty) (.node 17240343120 (.leaf 17226649440) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 16877460600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 16528271760 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 7482618000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 17407710320 (.node 17343045720 (.node 17293161600 (.leaf 17284847580) (.leaf 17304246960)) (.node 17355978640 (.leaf 17351999280) .empty)) (.node 17614637040 (.node 17459442000 (.leaf 17420643240) (.leaf 17525954160)) (.node 17692234560 (.leaf 17640502880) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 17817584400 (.node 17758746720 (.node 17725490640 (.leaf 17710141680) (.leaf 17750432700)) (.node 17808630840 (.leaf 17769832080) .empty)) (.node 17925027120 (.node 17873295440 (.leaf 17821563760) (.leaf 17886228360)) (.node 18023045040 (.leaf 17991539280) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 17705928240 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 18224331840 (.node 18175726800 (.node 18157819680 (.leaf 18106088000) (.leaf 18171513360)) (.node 18216017820 (.leaf 18191075760) .empty)) (.node 18338880560 (.node 18274215960 (.leaf 18235417200) (.leaf 18283169520)) (.node 18390612240 (.leaf 18351813480) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 18641311920 (.node 18571673120 (.node 18488630160 (.leaf 18457124400) (.leaf 18545807280)) (.node 18637098480 (.leaf 18623404800) .empty)) (.node 18689916960 (.node 18681602940 (.leaf 18656660880) .empty) (.node 18746647920 (.leaf 18701002320) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 18419711310 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 18080222160 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 19063124080 (.node 18885296430 (.node 18817398600 (.leaf 18804465680) (.leaf 18856197360)) (.node 19011392400 (.leaf 18922709520) .empty)) (.node 19212233040 (.node 19122246000 (.leaf 19088989920) (.leaf 19147188060)) (.node 19270050800 (.leaf 19214339760) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 19554575040 (.node 19388294640 (.node 19350881550 (.leaf 19321782480) (.leaf 19370791440)) (.node 19528709200 (.leaf 19476977520) .empty)) (.node 19670971320 (.node 19612773180 (.leaf 19587831120) .empty) (.node 19679924880 (.leaf 19677818160) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 19282983720 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 19994294320 (.node 19836376560 (.node 19787367600 (.leaf 19748568840) (.leaf 19816466670)) (.node 19942562640 (.leaf 19853879760) .empty)) (.node 20143403280 (.node 20053416240 (.leaf 20020160160) (.leaf 20078358300)) (.node 20201221040 (.leaf 20145510000) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 20543943420 (.node 20408147760 (.node 20282051790 (.leaf 20252952720) (.leaf 20319464880)) (.node 20519001360 (.leaf 20485745280) .empty)) (.node 20679739080 (.node 20666806160 (.leaf 20611095120) .empty) (.node 20951330400 (.leaf 20718537840) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 20214153960 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 19735635920 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 18748754640 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 17244556560 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 6026740720 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 11 1 4988412000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (11 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 3558400560 =
      [0, 266048640, 332560800, 598609440, 1995364800, 1995364800, 6983776800, 7648898400, 7848434880, 9511238880, 11506603680, 12836846880, 14167090080, 14898723840, 14965236000, 16827576480, 17559210240, 17958283200, 21483427680, 21815988480, 22281573600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 11 1 3558400560 = 4988412000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 11 1 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 11 1 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 11 1 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 11 1 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 11 1 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 11 1 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 11 1 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 11 1 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 11 1 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 11 1 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 11 1 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 11 1 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 11 1 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 11 1 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 11 1 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 11 1 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 11 1 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 11 1 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 11 1 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 11 1 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 11 1 20 phases = true := by
  decide +kernel

theorem exactSample_11_1 :
    ramseyMaxGap ((11 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((4988412000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 11 1 (by decide) 4988412000 3558400560 phases ?_ phasesBound witnessGap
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
