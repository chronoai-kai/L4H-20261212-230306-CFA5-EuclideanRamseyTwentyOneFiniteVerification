import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 897914160 (.node 532097280 (.node 465585120 (.node 387987600 (.leaf 275118480) .empty) (.leaf 491450960)) (.node 698377680 (.leaf 649368720) (.leaf 775975200))) (.node 1163962800 (.node 1060499440 (.node 1020705840 (.leaf 931170240) .empty) (.leaf 1109188080)) (.node 1687746060 (.leaf 1502570160) (.leaf 1739097360))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2444321880 (.node 2202575760 (.node 2161645200 (.node 2095133040 (.leaf 1949637690) .empty) (.leaf 2179784880)) (.node 2250328080 (.leaf 2211529320) (.leaf 2405523120))) (.node 2658736080 (.node 2560718160 (.leaf 2527462080) (.leaf 2599516920)) (.node 2893278960 (.leaf 2856999600) (.leaf 3026303280))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1916061840 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3957473520 (.node 3724680960 (.node 3425376240 (.node 3159327600 (.leaf 3097931760) .empty) (.leaf 3647083440)) (.node 3750546800 (.leaf 3738374640) (.leaf 3791193120))) (.node 4279801680 (.node 4157010000 (.leaf 4035071040) (.leaf 4190266080)) (.node 4368283920 (.leaf 4319595280) (.leaf 4423058640))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5470625160 (.node 5354228880 (.node 5095570480 (.node 4946841900 (.leaf 4761666000) .empty) (.leaf 5208733530)) (.node 5438880720 (.leaf 5420741040) (.leaf 5461671600))) (.node 5858612760 (.node 5786557920 (.leaf 5664618960) (.leaf 5819814000)) (.node 5975009040 (.leaf 5917831920) (.leaf 6116095440))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4684950270 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3078034960 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7050288960 (.node 6684472080 (.node 6418423440 (.node 6357027600 (.leaf 6337130800) .empty) (.leaf 6440594160)) (.node 6997470480 (.leaf 6906179280) (.leaf 7009642640))) (.node 7449361920 (.node 7343547120 (.node 7294166880 (.leaf 7216569360) .empty) (.leaf 7416105840)) (.node 7578691120 (.leaf 7538897520) (.leaf 7627379760))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8697976560 (.node 8354666320 (.node 8020761840 (.node 7944046110 (.leaf 7927199280) .empty) (.leaf 8205937740)) (.node 8639190560 (.leaf 8613324720) (.leaf 8679836880))) (.node 9078909840 (.node 8729721000 (.leaf 8720767440) (.leaf 8923714800)) (.node 9234104880 (.leaf 9117708600) (.leaf 9375191280))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7682154480 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10268738480 (.node 9699690000 (.node 9626657040 (.node 9616123440 (.leaf 9596226640) .empty) (.leaf 9677519280)) (.node 9943567920 (.leaf 9902637360) (.leaf 10256566320))) (.node 10553262720 (.node 10417467060 (.leaf 10309384800) (.leaf 10475665200)) (.node 10675201680 (.leaf 10602642960) (.leaf 10708457760))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 11872420560 (.node 11279857680 (.node 11186295120 (.node 11174042880 (.leaf 10941250320) .empty) (.leaf 11203141950)) (.node 11465033580 (.leaf 11329237920) (.leaf 11613762160))) (.node 11979863280 (.node 11938932720 (.leaf 11898286400) (.leaf 11957072400)) (.node 12182810640 (.leaf 11988816840) (.leaf 12338005680))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10797993360 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9544494960 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6285399120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 13161733200 (.node 12803590800 (.node 12648395760 (.node 12493200720 (.leaf 12454401960) .empty) (.leaf 12764792040)) (.node 12936615120 (.leaf 12885752880) (.leaf 12958785840))) (.node 13568480640 (.node 13515662160 (.node 13202663760 (.leaf 13195662480) .empty) (.leaf 13527834320)) (.node 13734761040 (.leaf 13676562900) (.leaf 13812358560))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 14724129420 (.node 14433138720 (.node 14057089200 (.node 13967553600 (.leaf 13934297520) .empty) (.leaf 14200346160)) (.node 14538953520 (.leaf 14462237790) (.leaf 14588333760))) (.node 15198028560 (.node 14872858000 (.leaf 14832211680) (.leaf 15157382240)) (.node 15238959120 (.leaf 15216168240) (.leaf 15247912680))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 13861738800 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 16217881680 (.node 15907491600 (.node 15635900280 (.node 15597101520 (.leaf 15514939440) .empty) (.leaf 15752296560)) (.node 16062686640 (.leaf 16023887880) (.leaf 16144848720))) (.node 16454758320 (.node 16420829040 (.leaf 16411875480) (.leaf 16443619920)) (.node 16786930160 (.leaf 16461759600) (.leaf 16827576480))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 35080048080 (.node 17226649440 (.node 17193393360 (.node 17120834640 (.leaf 17071454400) .empty) (.leaf 17197550370)) (.node 17459442000 (.leaf 17316185040) (.leaf 35018652240))) (.node 35578462920 (.node 35320980240 (.leaf 35284700880) (.leaf 35442667260)) (.node 35650517760 (.leaf 35617261680) (.leaf 35772456720))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 16935658740 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 15441906480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 36444968560 (.node 36228342150 (.node 36016334640 (.node 35998194960 (.leaf 35966450520) .empty) (.leaf 36082846800)) (.node 36282383280 (.leaf 36261918000) (.leaf 36438882480))) (.node 37014017040 (.node 36548431920 (.leaf 36490233780) (.leaf 36675409680)) (.node 37117480400 (.leaf 37068791760) (.leaf 37157274000))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 38177979840 (.node 37686528880 (.node 37479602160 (.node 37402004640 (.leaf 37280065680) .empty) (.leaf 37528611120)) (.node 37789992240 (.leaf 37712394720) (.leaf 37902861360))) (.node 38543796720 (.node 38339143920 (.leaf 38277748080) (.leaf 38462504080)) (.node 38701763100 (.leaf 38580076080) (.leaf 38837558760))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 37246809600 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 39487437990 (.node 39225546360 (.node 39068069040 (.node 39031552560 (.leaf 38909613600) .empty) (.leaf 39186747600)) (.node 39275430480 (.leaf 39257290800) (.leaf 39341942640))) (.node 39697978320 (.node 39537978480 (.leaf 39521013840) (.leaf 39541479120)) (.node 39749329620 (.leaf 39704064400) (.leaf 39807527760))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 40971490560 (.node 40661100480 (.node 40505905440 (.node 40416369840 (.leaf 40376576240) .empty) (.leaf 40539161520)) (.node 40738698000 (.leaf 40702883760) (.leaf 40945624720))) (.node 41437075680 (.node 41161957200 (.leaf 41049088080) (.leaf 41204283120)) (.node 41598239760 (.leaf 41536843920) (.leaf 41721599920))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 40273112880 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 38876357520 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 35927651760 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 12376804440 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 42445843440 (.node 42168709440 (.node 42006124160 (.node 41960858940 (.leaf 41839171920) .empty) (.leaf 42135453360)) (.node 42290648400 (.leaf 42222750570) (.leaf 42327164880))) (.node 42746533830 (.node 42534526320 (.node 42516386640 (.leaf 42484642200) .empty) (.leaf 42601038480)) (.node 42797074320 (.leaf 42780109680) (.leaf 42800574960))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 43798257360 (.node 43532208720 (.node 43066623600 (.node 43008425460 (.leaf 42963160240) .empty) (.leaf 43432440480)) (.node 43743838320 (.leaf 43635672080) (.leaf 43765001280))) (.node 44230586400 (.node 43961979600 (.leaf 43920196320) (.leaf 43997793840)) (.node 44421053040 (.leaf 44308183920) (.leaf 44463378960))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 42957074160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 45394549200 (.node 45061988400 (.node 44956351440 (.node 44857335600 (.leaf 44806441680) .empty) (.leaf 44980695760)) (.node 45219954780 (.leaf 45098267760) (.leaf 45265220000))) (.node 45586260720 (.node 45481846410 (.leaf 45427805280) (.leaf 45549744240)) (.node 45743738040 (.leaf 45704939280) (.leaf 45775482480))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 46791304560 (.node 46131725640 (.node 46039205520 (.node 46015329360 (.leaf 45860134320) .empty) (.leaf 46059670800)) (.node 46325719440 (.leaf 46267521300) (.leaf 46691536320))) (.node 47179292160 (.node 47002934160 (.leaf 46894767920) (.leaf 47057353200)) (.node 47256889680 (.leaf 47221075440) (.leaf 47489682240))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 45793622160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 44696171520 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 48357363600 (.node 48116431440 (.node 47955267360 (.node 47722474800 (.leaf 47680148880) .empty) (.leaf 48065537520)) (.node 48239791600 (.leaf 48215447280) (.leaf 48321084240))) (.node 48686901120 (.node 48524315840 (.node 48479050620 (.leaf 48402945360) .empty) (.leaf 48653645040)) (.node 48808840080 (.leaf 48740942250) (.leaf 48845356560))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 49950632160 (.node 49318766640 (.node 49274425200 (.node 49119230160 (.leaf 49002833880) .empty) (.leaf 49298301360)) (.node 49526617140 (.leaf 49390821480) (.leaf 49584815280))) (.node 50316449040 (.node 50153863760 (.leaf 50074904880) (.leaf 50262030000)) (.node 50480171280 (.leaf 50438388000) (.leaf 50515985520))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 48964035120 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 51580180080 (.node 50981570640 (.node 50844633840 (.node 50826375600 (.leaf 50748778080) .empty) (.leaf 50939244720)) (.node 51474543120 (.leaf 51214363200) (.leaf 51498887440))) (.node 51912740880 (.node 51662041200 (.leaf 51616459440) (.leaf 51738146460)) (.node 52067935920 (.leaf 52000038090) (.leaf 52261929720))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 53209728000 (.node 52649917320 (.node 52557397200 (.node 52533521040 (.leaf 52494722280) .empty) (.leaf 52577862480)) (.node 52843911120 (.leaf 52688716080) (.leaf 53128435360))) (.node 53575544880 (.node 53412959600 (.leaf 53334000720) (.leaf 53521125840)) (.node 53739267120 (.leaf 53697483840) (.leaf 53775081360))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 52378326000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 50582497680 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 47567279760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 54757983280 (.node 54240666480 (.node 54103729680 (.node 54085471440 (.leaf 54007873920) .empty) (.leaf 54198340560)) (.node 54733638960 (.leaf 54473459040) (.leaf 54735350670))) (.node 55259133930 (.node 54921137040 (.node 54875555280 (.leaf 54839275920) .empty) (.leaf 54997242300)) (.node 55343368080 (.leaf 55327031760) (.leaf 55521025560))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 56672055440 (.node 55947811920 (.node 55836958320 (.node 55816493040 (.leaf 55792616880) .empty) (.leaf 55909013160)) (.node 56387531200 (.leaf 56103006960) (.leaf 56468823840))) (.node 56956579680 (.node 56780221680 (.leaf 56732916240) (.leaf 56834640720)) (.node 57100689360 (.leaf 56998362960) (.leaf 57266969760))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 55637421840 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 58256338140 (.node 57994446510 (.node 57499762320 (.node 57457436400 (.leaf 57362825520) .empty) (.leaf 57732554880)) (.node 58098371760 (.leaf 58017079120) (.leaf 58180232880))) (.node 58780121400 (.node 58602463920 (.leaf 58586127600) (.leaf 58689590960)) (.node 59051712720 (.leaf 58896517680) (.leaf 59168109000))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 60359785200 (.node 59992012080 (.node 59727919680 (.node 59646627040 (.leaf 59362102800) .empty) (.leaf 59931151280)) (.node 60093736560 (.leaf 60039317520) (.leaf 60257458800))) (.node 60611831280 (.node 60526065600 (.leaf 60467867460) (.leaf 60603663120)) (.node 60625833840 (.leaf 60621921360) (.leaf 60707126480))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 59206907760 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 57344567280 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 61515433980 (.node 61276174960 (.node 61224443280 (.node 60991650720 (.leaf 60758858160) .empty) (.leaf 61253542350)) (.node 61379638320 (.leaf 61357467600) (.leaf 61439328720))) (.node 62039217240 (.node 61943983920 (.leaf 61845223440) (.leaf 61948686800)) (.node 62310808560 (.leaf 62155613520) (.leaf 62427204840))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 63516554640 (.node 63086783760 (.node 62815192440 (.node 62621198640 (.leaf 62504802360) .empty) (.leaf 62987015520)) (.node 63251107920 (.leaf 63190247120) (.leaf 63298413360))) (.node 63803068560 (.node 63726963300 (.leaf 63618881040) (.leaf 63785161440)) (.node 63870927120 (.leaf 63862758960) (.leaf 63884929680))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 62466003600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 64698424560 (.node 64512638190 (.node 64250746560 (.node 64017954000 (.leaf 63975628080) .empty) (.leaf 64483539120)) (.node 64616563440 (.leaf 64535270800) (.leaf 64638734160))) (.node 65207782640 (.node 64882612080 (.leaf 64774529820) (.leaf 65203079760)) (.node 65414709360 (.leaf 65298313080) (.leaf 65686300680))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 66986059140 (.node 66462275880 (.node 66074288280 (.node 66035489520 (.leaf 65880294480) .empty) (.leaf 66345879600)) (.node 66557509200 (.leaf 66510203760) (.leaf 66877976880))) (.node 67225318160 (.node 67121854800 (.leaf 67062164400) (.leaf 67144025520)) (.node 67277049840 (.leaf 67247950770) (.leaf 67509842400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 65725099440 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 63966222320 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 60716532240 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 53841593520 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 41802892560 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 43 7 21882500640) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (43 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 17459442000 =
      [0, 0, 4190266080, 4190266080, 11174042880, 11174042880, 33056543520, 33056543520, 36781224480, 36781224480, 56335799520, 56335799520, 58663725120, 58663725120, 62853991200, 72165693600, 72165693600, 81011810880, 81011810880, 98238460320, 98238460320] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 43 7 17459442000 = 21882500640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 43 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 43 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 43 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 43 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 43 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 43 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 43 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 43 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 43 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 43 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 43 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 43 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 43 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 43 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 43 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 43 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 43 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 43 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 43 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 43 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 43 7 20 phases = true := by
  decide +kernel

theorem exactSample_43_7 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((21882500640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 43 7 (by decide) 21882500640 17459442000 phases ?_ phasesBound witnessGap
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
