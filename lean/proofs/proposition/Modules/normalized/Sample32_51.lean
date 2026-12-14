import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 451891440 (.node 310390080 (.node 77597520 (.leaf 0) (.leaf 232792560)) (.node 365816880 (.leaf 340235280) (.leaf 376049520))) (.node 750109360 (.node 620780160 (.leaf 465585120) (.leaf 698377680)) (.node 1079310960 (.leaf 931170240) (.leaf 1163962800))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1707145440 (.node 1500218720 (.node 1396755360 (.leaf 1333266480) (.leaf 1417918320)) (.node 1605043440 (.leaf 1596291840) (.leaf 1629547920))) (.node 1862340480 (.node 1825583760 (.leaf 1784742960) (.leaf 1836474640)) (.node 1987690320 (.leaf 1962108720) (.leaf 1995364800))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1248614640 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2811417840 (.node 2394437760 (.node 2286844560 (.leaf 2250328080) (.leaf 2327925600)) (.node 2586584000 (.leaf 2483120640) (.leaf 2793510720))) (.node 2998915920 (.node 2871108240 (.leaf 2826766800) (.leaf 2922839920)) (.node 3336693360 (.leaf 3259095840) (.leaf 3491888400))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4057241760 (.node 3724680960 (.node 3635145360 (.leaf 3624912720) (.leaf 3672949280)) (.node 3957473520 (.leaf 3879876000) (.leaf 4009205200))) (.node 4423058640 (.node 4190266080 (.leaf 4121797680) (.leaf 4345461120)) (.node 4458872880 (.leaf 4456314720) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3569485920 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2028620880 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4966241280 (.node 4761666000 (.node 4655851200 (.leaf 4592362320) (.leaf 4677014160)) (.node 4846317840 (.leaf 4833869040) (.leaf 4855387680))) (.node 5254460640 (.node 5095570480 (.leaf 5043838800) (.leaf 5121436320)) (.node 5287716720 (.leaf 5282600400) (.leaf 5431826400))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6070513680 (.node 5664618960 (.node 5587021440 (.leaf 5525760240) (.leaf 5638753120)) (.node 5746300560 (.leaf 5742216480) (.leaf 6052606560))) (.node 6181935760 (.node 6106327920 (.leaf 6085862640) (.leaf 6130204080)) (.node 6518191680 (.leaf 6285399120) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5509423920 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6983776800 (.node 6828581760 (.node 6725118400 (.leaf 6668822160) (.leaf 6750984240)) (.node 6894241200 (.leaf 6884008560) (.leaf 6917264640))) (.node 7380893520 (.node 7268301040 (.leaf 7216569360) (.leaf 7316337600)) (.node 7604556960 (.leaf 7449361920) (.leaf 7682154480))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 8020761840 (.node 7837349520 (.node 7748666640 (.leaf 7717968720) (.leaf 7811483680)) (.node 7914947040 (.leaf 7851458160) (.leaf 7936110000))) (.node 8380532160 (.node 8190065520 (.leaf 8105413680) (.leaf 8354666320)) (.node 8541696240 (.leaf 8503775280) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7715410560 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6595789200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4507710480 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 9344958480 (.node 9001312320 (.node 8846117280 (.leaf 8690922240) (.leaf 8923714800)) (.node 9215846640 (.leaf 9027178160) (.leaf 9311702400))) (.node 9446477040 (.node 9378214560 (.leaf 9365423760) (.leaf 9441031600)) (.node 9667017360 (.leaf 9544494960) (.leaf 9777287520))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 10575433440 (.node 10209616560 (.node 10176360480 (.leaf 10113543440) (.leaf 10189151280)) (.node 10475665200 (.leaf 10242872640) (.leaf 10527396880))) (.node 11007762480 (.node 10708457760 (.leaf 10630860240) (.leaf 10863652800)) (.node 11050799760 (.leaf 11012878800) (.leaf 11096445360))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 10010080080 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 11639628000 (.node 11449161360 (.node 11279857680 (.leaf 11199908720) (.leaf 11364509520)) (.node 11613762160 (.leaf 11533813200) (.leaf 11618465040))) (.node 11805908400 (.node 11762871120 (.leaf 11717225520) (.leaf 11800792080)) (.node 11950018080 (.leaf 11836606320) (.leaf 12105213120))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 12700127440 (.node 12604054320 (.node 12338005680 (.leaf 12286274000) (.leaf 12570798240)) (.node 12637310400 (.leaf 12624519600) (.leaf 12670566480))) (.node 13036383360 (.node 12803590800 (.leaf 12725993280) (.leaf 12885752880)) (.node 13367193840 (.leaf 13269175920) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 12238237440 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 11174042880 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 13915821920 (.node 13587734160 (.node 13468712400 (.leaf 13448247120) (.leaf 13501968480)) (.node 13812358560 (.leaf 13597824240) (.leaf 13889956080))) (.node 14266858320 (.node 14045151120 (.leaf 13967553600) (.leaf 14122748640)) (.node 14433138720 (.leaf 14271974640) (.leaf 14459004560))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 15002187200 (.node 14877560880 (.node 14708257200 (.leaf 14699187360) (.leaf 14792909040)) (.node 14962212720 (.leaf 14898723840) (.leaf 14976321360))) (.node 15131516400 (.node 15095702160 (.leaf 15065004240) (.leaf 15098260320)) (.node 15364308960 (.leaf 15209113920) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 14623605360 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 15929662320 (.node 15674699040 (.node 15545369840 (.leaf 15497333280) (.leaf 15597101520)) (.node 15896406240 (.leaf 15829894080) (.leaf 15919429680))) (.node 16144848720 (.node 16062686640 (.leaf 15985089120) (.leaf 16088552480)) (.node 16295479200 (.leaf 16217881680) (.leaf 16528271760))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 17287910640 (.node 16761064320 (.node 16727808240 (.leaf 16683466800) (.leaf 16743157200)) (.node 17226649440 (.leaf 17071454400) (.leaf 17267730480))) (.node 17525954160 (.node 17381844480 (.leaf 17304246960) (.leaf 17508450960)) (.node 17559210240 (.leaf 17531070480) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 16631735120 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 15432777360 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 13372639280 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 8546812560 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 18054356320 (.node 17847429600 (.node 17718100400 (.leaf 17692234560) (.leaf 17769832080)) (.node 17979801840 (.leaf 17958283200) (.leaf 18052004880))) (.node 18305960400 (.node 18157819680 (.leaf 18136656720) (.leaf 18221308560)) (.node 18357356160 (.leaf 18354798000) (.leaf 18390612240))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 19188758160 (.node 18933794880 (.node 18804465680 (.leaf 18623404800) (.leaf 18856197360)) (.node 19140721600 (.leaf 19088989920) (.leaf 19178525520))) (.node 19554575040 (.node 19321782480 (.leaf 19244184960) (.leaf 19476977520)) (.node 19890830960 (.leaf 19814754960) (.leaf 19942562640))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 18468209760 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 20563342800 (.node 20330550240 (.node 20020160160 (.leaf 20002253040) (.leaf 20227086880)) (.node 20485745280 (.leaf 20419233120) (.leaf 20526826320))) (.node 20951330400 (.node 20825980560 (.leaf 20818306080) (.leaf 20851562160)) (.node 21028927920 (.leaf 20977196240) (.leaf 21106525440))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 21649708080 (.node 21416915520 (.node 21217379040 (.leaf 21208627440) (.leaf 21395752560)) (.node 21480404400 (.leaf 21429167760) (.leaf 21565056240))) (.node 22192890720 (.node 21882500640 (.leaf 21734359920) (.leaf 22115293200)) (.node 22361779440 (.leaf 22348085760) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 21184122960 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 19986904080 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 46625024160 (.node 22880183040 (.node 22736073360 (.leaf 22473435600) (.leaf 22813670880)) (.node 23261348880 (.leaf 23245999920) (.leaf 23279256000))) (.node 47024097120 (.node 46990841040 (.leaf 46818691920) (.leaf 47006190000)) (.node 47489682240 (.leaf 47423170080) (.leaf 47567279760))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 48484341360 (.node 47955267360 (.node 47855499120 (.leaf 47829917520) (.leaf 47941573680)) (.node 48188059920 (.leaf 48110462400) (.leaf 48420852480))) (.node 48822948720 (.node 48653645040 (.leaf 48568993200) (.leaf 48738296880)) (.node 48886437600 (.leaf 48874185360) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 47822243040 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 49884120000 (.node 49477372560 (.node 49352022720 (.leaf 49196827680) (.leaf 49451790960)) (.node 49740010320 (.leaf 49485047040) (.leaf 49817607840))) (.node 50316449040 (.node 50283192960 (.leaf 49972802880) (.leaf 50301100080)) (.node 50412522160 (.leaf 50360790480) (.leaf 50488598160))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 51214363200 (.node 51114594960 (.node 50981570640 (.leaf 50826375600) (.leaf 51059168160)) (.node 51162631520 (.leaf 51124827600) (.leaf 51200669520))) (.node 51679948320 (.node 51447155760 (.leaf 51369558240) (.leaf 51498887440)) (.node 51945996960 (.leaf 51912740880) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 50748778080 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 49119230160 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 22447854000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 52345069920 (.node 52166696400 (.node 52082044560 (.leaf 51997392720) (.leaf 52145533440)) (.node 52251348240 (.leaf 52248996800) (.leaf 52323551280))) (.node 52585252720 (.node 52533521040 (.leaf 52455923520) (.leaf 52574361840)) (.node 52736468400 (.leaf 52611118560) (.leaf 52744142880))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 53335362080 (.node 53035622640 (.node 52921508640 (.leaf 52794902160) (.leaf 52999106160)) (.node 53143215840 (.leaf 53076703680) (.leaf 53231898720))) (.node 53619886320 (.node 53560195920 (.leaf 53542288800) (.leaf 53575544880)) (.node 54007873920 (.leaf 53671618000) (.leaf 54085471440))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 52777398960 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 54806019840 (.node 54473459040 (.node 54373690800 (.leaf 54318264000) (.leaf 54383923440)) (.node 54706251600 (.leaf 54628654080) (.leaf 54757983280))) (.node 55171836720 (.node 54939044160 (.leaf 54870575760) (.leaf 55094239200)) (.node 55207650960 (.leaf 55205092800) (.leaf 55238348880))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 55595095920 (.node 55404629280 (.node 55327031760 (.leaf 55301165920) (.leaf 55341140400)) (.node 55510444080 (.leaf 55425792240) (.leaf 55582647120))) (.node 55844348560 (.node 55715019360 (.leaf 55604165760) (.leaf 55792616880)) (.node 56031378480 (.leaf 55870214400) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 55256488560 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 54240666480 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 56705528880 (.node 56387531200 (.node 56258202000 (.leaf 56180604480) (.leaf 56335799520)) (.node 56490994560 (.leaf 56413397040) (.leaf 56495078640))) (.node 56855106000 (.node 56801384640 (.leaf 56715618960) (.leaf 56834640720)) (.node 57034177200 (.leaf 56930713840) (.leaf 57266969760))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 57678833520 (.node 57577359840 (.node 57473896480 (.leaf 57417600240) (.leaf 57499762320)) (.node 57643019280 (.leaf 57632786640) (.leaf 57666042720))) (.node 58065115680 (.node 57965347440 (.leaf 57732554880) (.leaf 58017079120)) (.node 58353335040 (.leaf 58198140000) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 57344567280 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 58769539920 (.node 58586127600 (.node 58466746800 (.leaf 58464188640) (.leaf 58497444720)) (.node 58684888080 (.leaf 58663725120) (.leaf 58689590960))) (.node 59103444400 (.node 58938843600 (.leaf 58854191760) (.leaf 59023495440)) (.node 59252553360 (.leaf 59129310240) (.leaf 59290474320))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 60093736560 (.node 59775956240 (.node 59594895360 (.leaf 59439700320) (.leaf 59672492880)) (.node 59964624720 (.leaf 59827687920) (.leaf 60060480480))) (.node 60293273040 (.node 60126992640 (.leaf 60114201840) (.leaf 60189809680)) (.node 60526065600 (.leaf 60415795440) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 59295590640 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 58430932560 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 56036494800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 51948555120 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 17566884720 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 32 51 17459442000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (32 * maximumGapScale : ℕ) 21
      (51 * (maximumGapScale / 10) : ℕ) 60526065600 =
      [0, 0, 2095133040, 2095133040, 9544494960, 9544494960, 14898723840, 14898723840, 22348085760, 22348085760, 28866277440, 28866277440, 37479602160, 37479602160, 54939044160, 54939044160, 57965347440, 57965347440, 69837768000, 71001730800, 71001730800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 32 51 60526065600 = 17459442000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 32 51 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 32 51 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 32 51 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 32 51 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 32 51 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 32 51 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 32 51 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 32 51 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 32 51 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 32 51 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 32 51 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 32 51 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 32 51 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 32 51 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 32 51 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 32 51 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 32 51 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 32 51 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 32 51 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 32 51 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 32 51 20 phases = true := by
  decide +kernel

theorem exactSample_32_51 :
    ramseyMaxGap ((32 : ℕ) : ℝ) 21 (((51 : ℕ) : ℝ)/10) =
      ((17459442000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 32 51 (by decide) 17459442000 60526065600 phases ?_ phasesBound witnessGap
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
