import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 387987600 (.node 232792560 (.node 68468400 (.leaf 0) (.leaf 129329200)) (.node 317444400 (.leaf 268606800) .empty)) (.node 581981400 (.node 529074000 (.leaf 465585120) .empty) (.node 698377680 (.leaf 626749200) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1551950400 (.node 1163962800 (.node 931170240 (.leaf 890089200) (.leaf 984891600)) (.node 1396755360 (.leaf 1319157840) .empty)) (.node 1681279600 (.node 1629547920 (.leaf 1587222000) .empty) (.node 1798851600 (.leaf 1745944200) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 775975200 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2560718160 (.node 2327925600 (.node 2069267200 (.leaf 1939938000) (.leaf 2198596400)) (.node 2457254800 (.leaf 2396394000) .empty)) (.node 2715913200 (.node 2645370000 (.leaf 2596532400) .empty) (.node 2856999600 (.leaf 2793510720) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3259095840 (.node 3026303280 (.node 3001798800 (.leaf 2954674800) .empty) (.node 3218014800 (.leaf 3103900800) .empty)) (.node 3491888400 (.node 3362559200 (.leaf 3312817200) .empty) (.node 3670959600 (.leaf 3647083440) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2909907000 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1899097200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4267863600 (.node 4009205200 (.node 3915147600 (.leaf 3902698800) (.leaf 3957473520)) (.node 4190266080 (.leaf 4126777200) .empty)) (.node 4655851200 (.node 4526522000 (.leaf 4397192800) .empty) (.node 4785180400 (.leaf 4724319600) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5237832600 (.node 5043838800 (.node 4973295600 (.leaf 4924458000) .empty) (.node 5184925200 (.leaf 5121436320) .empty)) (.node 5354228880 (.node 5329724400 (.leaf 5282600400) .empty) (.node 5587021440 (.leaf 5431826400) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4888643760 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6207801600 (.node 5975009040 (.node 5690484800 (.leaf 5664618960) (.leaf 5819814000)) (.node 6052606560 (.leaf 5998885200) .empty)) (.node 6285399120 (.node 6243073200 (.leaf 6230624400) .empty) (.node 6454702800 (.leaf 6432426000) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7216569360 (.node 6983776800 (.node 6854447600 (.leaf 6595789200) .empty) (.node 7113106000 (.leaf 7052245200) .empty)) (.node 7512850800 (.node 7449361920 (.leaf 7371764400) .empty) (.node 7610526000 (.leaf 7565758200) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 6518191680 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 5640742800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3879876000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 8018410400 (.node 7914947040 (.node 7736929200 (.leaf 7724480400) (.leaf 7759752000)) (.node 7992544560 (.leaf 7968668400) .empty)) (.node 8326810800 (.node 8302934640 (.leaf 8147739600) .empty) (.node 8558550000 (.leaf 8535727200) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 8846117280 (.node 8729721000 (.node 8684953200 (.leaf 8613324720) .empty) (.node 8782628400 (.leaf 8760351600) .empty)) (.node 9311702400 (.node 9182373200 (.leaf 8923714800) .empty) (.node 18712940400 (.leaf 18701002320) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 8570998800 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19270050800 (.node 19088989920 (.node 19011392400 (.leaf 18882063200) (.leaf 19052233200)) (.node 19239620400 (.leaf 19205386200) .empty)) (.node 19399380000 (.node 19364108400 (.leaf 19321782480) .empty) (.node 19575738000 (.leaf 19554575040) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20252952720 (.node 20061241200 (.node 20020160160 (.leaf 19966438800) .empty) (.node 20175355200 (.leaf 20154934800) .empty)) (.node 20485745280 (.node 20422256400 (.leaf 20324581200) .empty) (.node 20682723600 (.leaf 20633886000) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 19787367600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18752734000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 21533311800 (.node 21080659600 (.node 21028927920 (.leaf 20951330400) (.leaf 21040866000)) (.node 21468647200 (.leaf 21339318000) .empty)) (.node 21649708080 (.node 21597976400 (.leaf 21567546000) .empty) (.node 21727305600 (.leaf 21692034000) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 22482860400 (.node 22115293200 (.node 21903663600 (.leaf 21882500640) .empty) (.node 22389166800 (.leaf 22348085760) .empty)) (.node 22750182000 (.node 22652506800 (.leaf 22503280800) .empty) (.node 22961811600 (.leaf 22813670880) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 21856634800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 23585562000 (.node 23356853520 (.node 23073850800 (.leaf 23046463440) (.leaf 23279256000)) (.node 23408585200 (.leaf 23368791600) .empty)) (.node 23744841120 (.node 23726934000 (.leaf 23667243600) .empty) (.node 23861237400 (.leaf 23796572800) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 24210426240 (.node 24019959600 (.node 23977633680 (.leaf 23925902000) .empty) (.node 24184560400 (.leaf 24055231200) .empty)) (.node 24676011360 (.node 24443218800 (.leaf 24231589200) .empty) (.node 24980432400 (.leaf 24831206400) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 23895471600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 23010649200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 20718537840 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 7682154480 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 25501366800 (.node 25338574800 (.node 25141596480 (.leaf 25089864800) (.leaf 25289737200)) (.node 25401776400 (.leaf 25374389040) .empty)) (.node 25696717200 (.node 25684779120 (.leaf 25607181600) .empty) (.node 25913487600 (.leaf 25736510800) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 26305559280 (.node 26189163000 (.node 26072766720 (.leaf 26054859600) (.leaf 26124498400)) (.node 26253827600 (.leaf 26223397200) .empty)) (.node 26512486000 (.node 26383156800 (.leaf 26347885200) .empty) (.node 26559514800 (.leaf 26538351840) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 25995169200 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 27417790400 (.node 27159132000 (.node 27003936960 (.leaf 26908081200) (.leaf 27016189200)) (.node 27391924560 (.leaf 27353125800) .empty)) (.node 27666500400 (.node 27617662800 (.leaf 27469522080) .empty) (.node 27729702000 (.leaf 27702314640) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 28400692320 (.node 28024642800 (.node 28012704720 (.leaf 27935107200) .empty) (.node 28382785200 (.leaf 28323094800) .empty)) (.node 28675810800 (.node 28633484880 (.leaf 28581753200) .empty) (.node 28740927600 (.leaf 28711082400) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 27829292400 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 26771144400 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 29487057600 (.node 29236006800 (.node 28887440400 (.leaf 28866277440) (.leaf 29099070000)) (.node 29344114800 (.leaf 29331862560) .empty)) (.node 29745716000 (.node 29719850160 (.leaf 29681051400) .empty) (.node 29994426000 (.leaf 29945588400) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 30446816400 (.node 30263032800 (.node 30157218000 (.leaf 30057627600) .empty) (.node 30352568400 (.leaf 30340630320) .empty)) (.node 30728617920 (.node 30710710800 (.leaf 30651020400) .empty) (.node 30909678800 (.leaf 30742311600) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 30030240240 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 31563932400 (.node 31194203040 (.node 31068853200 (.leaf 31039008000) (.leaf 31168337200)) (.node 31426995600 (.leaf 31215366000) .empty)) (.node 31814983200 (.node 31737385680 (.leaf 31659788160) .empty) (.node 32047775760 (.leaf 32008977000) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 32680494000 (.node 32358165840 (.node 32332300000 (.leaf 32273514000) .empty) (.node 32590958400 (.leaf 32485143600) .empty)) (.node 33038636400 (.node 32978946000 (.leaf 32774742000) .empty) (.node 33070237200 (.leaf 33056543520) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 32125373280 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 30961410480 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 28840411600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 33543291600 (.node 33396778800 (.node 33289336080 (.leaf 33237604400) (.leaf 33366933600)) (.node 33522128640 (.leaf 33496262800) .empty)) (.node 33891858000 (.node 33877443600 (.leaf 33754921200) .empty) (.node 34065311280 (.leaf 33987713760) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 34686091440 (.node 34576542000 (.node 34375701360 (.leaf 34336902600) .empty) (.node 34660225600 (.leaf 34601439600) .empty)) (.node 35008419600 (.node 34918884000 (.leaf 34813069200) .empty) (.node 35366562000 (.leaf 35306871600) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 34142908800 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 35850054240 (.node 35694859200 (.node 35500865400 (.leaf 35398162800) (.leaf 35565530000)) (.node 35824188400 (.leaf 35724704400) .empty)) (.node 36082846800 (.node 35953517600 (.leaf 35871217200) .empty) (.node 36341505200 (.leaf 36205369200) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 37014017040 (.node 36781224480 (.node 36703626960 (.leaf 36470834400) .empty) (.node 36988151200 (.leaf 36904467600) .empty)) (.node 37308070800 (.node 37246809600 (.leaf 37140994800) .empty) (.node 37479602160 (.leaf 37352624400) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 36393236880 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 35384469120 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 38052630000 (.node 37828791000 (.node 37712394720 (.leaf 37694487600) (.leaf 37726088400)) (.node 38022784800 (.leaf 37893455600) .empty)) (.node 38199142800 (.node 38177979840 (.leaf 38152114000) .empty) (.node 38410772400 (.leaf 38281443200) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 39109150080 (.node 38768914800 (.node 38721162480 (.leaf 38669430800) .empty) (.node 39031552560 (.leaf 38798760000) .empty)) (.node 39468920400 (.node 39341942640 (.leaf 39232393200) .empty) (.node 39635996400 (.leaf 39574735200) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 38643564960 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 40350710400 (.node 40040320320 (.node 39962722800 (.leaf 39807527760) (.leaf 40022413200)) (.node 40221381200 (.leaf 40156716600) .empty)) (.node 40480039600 (.node 40428307920 (.leaf 40380555600) .empty) (.node 40527068400 (.leaf 40505905440) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 41320679400 (.node 41049088080 (.node 40997356400 (.leaf 40738698000) .empty) (.node 41126685600 (.leaf 41096840400) .empty)) (.node 41669868240 (.node 41560318800 (.leaf 41437075680) .empty) (.node 41902660800 (.leaf 41796846000) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 40609368800 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 39680550000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 37634797200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 33172939800 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 25025200200 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 28 5 14484870400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (28 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 38281443200 =
      [0, 905304400, 2069267200, 5043838800, 7242435200, 10346336000, 11251640400, 17459442000, 18106088000, 22244622400, 22632610000, 23796572800, 24701877200, 24831206400, 25736510800, 25736510800, 40221381200, 41902660800, 49145096000, 54318264000, 55740885200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 28 5 38281443200 = 14484870400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 28 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 28 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 28 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 28 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 28 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 28 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 28 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 28 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 28 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 28 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 28 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 28 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 28 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 28 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 28 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 28 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 28 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 28 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 28 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 28 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 28 5 20 phases = true := by
  decide +kernel

theorem exactSample_28_5 :
    ramseyMaxGap ((28 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((14484870400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 28 5 (by decide) 14484870400 38281443200 phases ?_ phasesBound witnessGap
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
