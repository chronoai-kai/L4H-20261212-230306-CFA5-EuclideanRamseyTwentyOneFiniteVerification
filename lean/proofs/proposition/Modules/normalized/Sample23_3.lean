import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 543182640 (.node 411863760 (.node 299304720 (.node 232792560 (.leaf 25865840) .empty) (.leaf 387987600)) (.node 483492240 (.leaf 465585120) (.leaf 523783260))) (.node 698377680 (.node 631865520 (.leaf 613725840) (.leaf 656051760)) (.node 814773960 (.leaf 725765040) (.leaf 820900080))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1330243200 (.node 1086365280 (.node 1008767760 (.node 964426320 (.leaf 931170240) .empty) (.leaf 1081800720)) (.node 1163962800 (.leaf 1105764660) (.leaf 1296987120))) (.node 1422621200 (.node 1363499280 (.leaf 1333266480) (.leaf 1367656290)) (.node 1696060080 (.leaf 1629547920) (.leaf 1736990640))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 905304400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2095133040 (.node 1939938000 (.node 1880247600 (.node 1862340480 (.leaf 1808619120) .empty) (.leaf 1920538620)) (.node 2028620880 (.leaf 2010481200) (.leaf 2052807120))) (.node 2302059760 (.node 2211529320 (.leaf 2146864720) (.leaf 2242159920)) (.node 2361181680 (.leaf 2327925600) (.leaf 2405523120))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2764411650 (.node 2726998560 (.node 2560718160 (.leaf 2483120640) (.leaf 2693742480)) (.node 2754711960 (.leaf 2730021840) (.leaf 2760254640))) (.node 3133746000 (.node 2834591760 (.leaf 2819376560) (.leaf 3026303280)) (.node 3205374480 (.leaf 3181498320) (.leaf 3259095840))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2478556080 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1784742960 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 3724680960 (.node 3491888400 (.node 3407236560 (.node 3336693360 (.leaf 3317293980) .empty) (.leaf 3425376240)) (.node 3608284680 (.leaf 3543620080) (.leaf 3638915280))) (.node 3879876000 (.node 3802278480 (.leaf 3757937040) (.leaf 3875311440)) (.node 4084451280 (.leaf 3957473520) (.leaf 4090497840))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 4602129840 (.node 4231347120 (.node 4161167010 (.node 4151467320 (.leaf 4126777200) .empty) (.leaf 4216131920)) (.node 4530501360 (.leaf 4423058640) (.leaf 4578253680))) (.node 4772247480 (.node 4714049340 (.leaf 4655851200) (.leaf 4733448720)) (.node 4803991920 (.leaf 4788875520) (.leaf 4822131600))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4123753920 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 5487253200 (.node 5276631360 (.node 5060175120 (.node 5005040040 (.leaf 4940375440) .empty) (.leaf 5154692400)) (.node 5457692240 (.leaf 5354228880) (.leaf 5481206640))) (.node 5557922370 (.node 5523532560 (.leaf 5520509280) (.leaf 5548222680)) (.node 5628102480 (.leaf 5612887280) (.leaf 5819814000))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 6200747280 (.node 5998885200 (.node 5975009040 (.leaf 5927256720) (.leaf 5984138160)) (.node 6110804700 (.leaf 6052606560) (.leaf 6185630880))) (.node 6401795400 (.node 6285399120 (.leaf 6218886960) (.leaf 6337130800)) (.node 6551447760 (.leaf 6456930480) (.leaf 6663687030))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 5855628240 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 4888643760 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3277002960 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 7252383600 (.node 6920287920 (.node 6877962000 (.node 6854447600 (.leaf 6750984240) .empty) (.leaf 6884008560)) (.node 7024857840 (.leaf 6944978040) (.leaf 7216569360))) (.node 7395640560 (.node 7371764400 (.leaf 7324012080) (.leaf 7380893520)) (.node 7507560060 (.leaf 7449361920) (.leaf 7526959440))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 8060442390 (.node 7733886160 (.node 7615642320 (.node 7597502640 (.leaf 7582386240) .empty) (.leaf 7682154480)) (.node 7878190320 (.leaf 7798550760) (.leaf 7948203120))) (.node 8251202960 (.node 8096007920 (.leaf 8070142080) (.leaf 8147739600)) (.node 8280763920 (.leaf 8274717360) (.leaf 8341733400))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 7549130160 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 8945885520 (.node 8777648880 (.node 8720767440 (.node 8649138960 (.leaf 8613324720) .empty) (.leaf 8768519760)) (.node 8904315420 (.leaf 8846117280) (.leaf 8923714800))) (.node 9012397680 (.node 8979141600 (.leaf 8951932080) (.leaf 8994258000)) (.node 9130641520 (.leaf 9078909840) (.leaf 9133684560))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 9677519280 (.node 9466897440 (.node 9344958480 (.leaf 9274945680) (.leaf 9457197750)) (.node 9544494960 (.leaf 9492763280) (.leaf 9671472720))) (.node 9974265840 (.node 9829019200 (.leaf 9738488760) (.leaf 9854885040)) (.node 10045894320 (.leaf 10010080080) (.leaf 10117522800))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 9195306120 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 8432263840 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 10391013360 (.node 10320470160 (.node 10242872640 (.node 10174404240 (.leaf 10165275120) .empty) (.leaf 10301070780)) (.node 10348687440 (.leaf 10342640880) (.leaf 10375896960))) (.node 10530439920 (.node 10475665200 (.leaf 10409153040) (.leaf 10527396880)) (.node 10696205520 (.leaf 10592061480) (.leaf 10853953110))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 11174042880 (.node 11074274640 (.node 10941250320 (.leaf 10889518640) (.leaf 11068228080)) (.node 11115844740 (.leaf 11096445360) (.leaf 11135244120))) (.node 11406835440 (.node 11251640400 (.leaf 11225774560) (.leaf 11371021200)) (.node 11514278160 (.leaf 11442649680) (.leaf 11562030480))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 10863652800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 11924152240 (.node 11745442800 (.node 11717225520 (.node 11697826140 (.leaf 11678426760) .empty) (.leaf 11739396240)) (.node 11787768720 (.leaf 11772652320) (.leaf 11872420560))) (.node 12250708470 (.node 11950018080 (.leaf 11927195280) (.leaf 12092960880)) (.node 12283230960 (.leaf 12260408160) (.leaf 12286274000))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 12648395760 (.node 12493200720 (.node 12464983440 (.leaf 12437773920) (.leaf 12471030000)) (.node 12531999480 (.leaf 12512600100) (.leaf 12570798240))) (.node 25640437680 (.node 12803590800 (.leaf 12767776560) (.leaf 25636280670)) (.node 25673693760 (.leaf 25670670480) (.leaf 25706949840))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 12338005680 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 11639628000 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 10126476360 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 6673386720 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 26189163000 (.node 25995169200 (.node 25922136240 (.node 25917571680 (.leaf 25898172300) .empty) (.leaf 25943437520)) (.node 26098632560 (.leaf 26072766720) (.leaf 26183036880))) (.node 26347885200 (.node 26279693440 (.leaf 26278171920) (.leaf 26305559280)) (.node 26390211120 (.leaf 26372071440) (.leaf 26448816240))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 27003936960 (.node 26704632240 (.node 26592073200 (.node 26520444720 (.leaf 26480153700) .empty) (.leaf 26615949360)) (.node 26771144400 (.leaf 26742045330) (.leaf 26978071120))) (.node 27236729520 (.node 27067425840 (.leaf 27037193040) (.leaf 27070449120)) (.node 27314327040 (.leaf 27294927660) (.leaf 27340192880))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 26460754320 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 27768826800 (.node 27676448800 (.node 27604296720 (.node 27585918360 (.leaf 27469522080) .empty) (.leaf 27674927280)) (.node 27735570720 (.leaf 27702314640) (.leaf 27744640560))) (.node 27917200080 (.node 27857509680 (.leaf 27845571600) (.leaf 27876909060)) (.node 28012704720 (.leaf 27988828560) (.leaf 28030962960))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 28467204480 (.node 28400692320 (.node 28167899760 (.leaf 28138800690) (.leaf 28374826480)) (.node 28433948400 (.leaf 28421855280) (.leaf 28464181200))) (.node 28736948240 (.node 28691683020 (.leaf 28633484880) (.leaf 28711082400)) (.node 28866277440 (.leaf 28788679920) (.leaf 28943874960))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 28101387600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 27391924560 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 29254265040 (.node 29132326080 (.node 29073204160 (.node 29071682640 (.leaf 29001052080) .empty) (.leaf 29099070000)) (.node 29165582160 (.leaf 29141395920) (.leaf 29242326960))) (.node 29498142960 (.node 29409460080 (.leaf 29313955440) (.leaf 29427718320)) (.node 29535556050 (.leaf 29525856360) (.leaf 29564655120))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 30263032800 (.node 30030240240 (.node 29830703760 (.node 29818610640 (.leaf 29797447680) .empty) (.leaf 29860936560)) (.node 30107837760 (.leaf 30088438380) (.leaf 30133703600))) (.node 30495825360 (.node 30379429080 (.leaf 30340630320) (.leaf 30422311920)) (.node 30538151280 (.leaf 30529081440) (.leaf 30562337520))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 29771581840 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 30961410480 (.node 30824473680 (.node 30710710800 (.node 30651020400 (.leaf 30639082320) .empty) (.leaf 30806215440)) (.node 30922611720 (.leaf 30894898320) (.leaf 30932311410))) (.node 31215366000 (.node 31180509360 (.leaf 31168337200) (.leaf 31194203040)) (.node 31257691920 (.leaf 31227459120) (.leaf 31426995600))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 31819067280 (.node 31560019920 (.node 31530458960 (.leaf 31504593120) (.leaf 31543391880)) (.node 31737385680 (.leaf 31659788160) (.leaf 31776184440))) (.node 31959092880 (.node 31925836800 (.leaf 31892580720) (.leaf 31934906640)) (.node 32035837680 (.leaf 31964209200) (.leaf 32047775760))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 31485193740 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 30567453840 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 28982673720 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 32565092560 (.node 32319367080 (.node 32228836640 (.node 32221229040 (.leaf 32202970800) .empty) (.leaf 32291653680)) (.node 32358165840 (.leaf 32329066770) (.leaf 32513360880))) (.node 32624214480 (.node 32590958400 (.leaf 32577264720) (.leaf 32612121360)) (.node 32881949100 (.leaf 32823750960) (.leaf 32927214320))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 33360964560 (.node 33289336080 (.node 33172939800 (.node 33134141040 (.leaf 33056543520) .empty) (.leaf 33240327120)) (.node 33331662000 (.leaf 33322592160) (.leaf 33355848240))) (.node 33599726160 (.node 33434831430 (.leaf 33432593040) (.leaf 33444531120)) (.node 33716122440 (.leaf 33625592000) (.leaf 33754921200))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 32956775280 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 34330055760 (.node 34020969840 (.node 33987713760 (.node 33974020080 (.leaf 33961847920) .empty) (.leaf 34008876720)) (.node 34278704460 (.leaf 34220506320) (.leaf 34323969680))) (.node 34569695160 (.node 34453298880 (.leaf 34353530640) (.leaf 34530896400)) (.node 34686091440 (.leaf 34637082480) (.leaf 34719347520))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 35203408240 (.node 34841286480 (.node 34829348400 (.leaf 34757719920) (.leaf 34831586790)) (.node 35112877800 (.leaf 35022347360) (.leaf 35151676560))) (.node 35384469120 (.node 35358603280 (.leaf 35306871600) (.leaf 35370775440)) (.node 35417725200 (.leaf 35405632080) (.leaf 35617261680))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 34728417360 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 33910116240 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 36116102880 (.node 35927651760 (.node 35750286000 (.node 35726811120 (.leaf 35720725040) .empty) (.leaf 35850054240)) (.node 36058342320 (.leaf 35966450520) (.leaf 36082846800))) (.node 36228342150 (.node 36154475280 (.leaf 36125172720) (.leaf 36226103760)) (.node 36509633160 (.leaf 36238041840) (.leaf 36548431920))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 37117480400 (.node 36814480560 (.node 36781224480 (.leaf 36703626960) (.leaf 36802387440)) (.node 37014017040 (.leaf 36897620760) (.leaf 37072215180))) (.node 37455097680 (.node 37147041360 (.leaf 37123566480) (.leaf 37363205880)) (.node 37551230640 (.leaf 37479602160) (.leaf 37625097510))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 36600163600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 38177979840 (.node 37996918960 (.node 37906388520 (.node 37886989140 (.leaf 37841723920) .empty) (.leaf 37945187280)) (.node 38144723760 (.leaf 38100382320) (.leaf 38156816880))) (.node 38449571160 (.node 38211235920 (.leaf 38199142800) (.leaf 38410772400)) (.node 38514235760 (.leaf 38468970540) (.leaf 38520321840))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 39238479280 (.node 38947986000 (.node 38804729040 (.leaf 38721162480) (.leaf 38876357520)) (.node 39031552560 (.leaf 39021852870) (.leaf 39208918320))) (.node 39497137680 (.node 39303143880 (.leaf 39283744500) (.leaf 39341942640)) (.node 39553572240 (.leaf 39541479120) (.leaf 39574735200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 38543796720 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 37634797200 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 35675459820 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 32107466160 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 25839974160 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 23 3 11290439160) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (23 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 34569695160 =
      [0, 0, 1280359080, 7100173080, 8147739600, 11174042880, 12803590800, 13618364760, 17110253160, 17692234560, 18274215960, 20020160160, 20369349000, 21533311800, 21649708080, 23861237400, 35151676560, 35151676560, 45045360360, 46558512000, 50632381800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 23 3 34569695160 = 11290439160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 23 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 23 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 23 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 23 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 23 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 23 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 23 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 23 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 23 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 23 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 23 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 23 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 23 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 23 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 23 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 23 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 23 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 23 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 23 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 23 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 23 3 20 phases = true := by
  decide +kernel

theorem exactSample_23_3 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((11290439160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 23 3 (by decide) 11290439160 34569695160 phases ?_ phasesBound witnessGap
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
