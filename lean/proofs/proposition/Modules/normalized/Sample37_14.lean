import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 931170240 (.node 552882330 (.node 332560800 (.node 328648320 (.leaf 77597520) .empty) (.leaf 465585120)) (.node 737176440 (.leaf 719540640) (.leaf 775975200))) (.node 1396755360 (.node 1189828640 (.node 1064194560 (.leaf 1040719680) .empty) (.leaf 1241560320)) (.node 1603682080 (.leaf 1543782240) (.leaf 1629547920))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2128389120 (.node 1978736760 (.node 1810608800 (.node 1795828320 (.leaf 1762572240) .empty) (.leaf 1862340480)) (.node 2031644160 (.leaf 2017535520) (.leaf 2056334280))) (.node 2494206000 (.node 2431388960 (.leaf 2327925600) (.leaf 2492249760)) (.node 2638315680 (.leaf 2531619090) (.leaf 2715913200))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1687746060 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3591656640 (.node 3343747680 (.node 3225839760 (.node 3192583680 (.leaf 2860022880) .empty) (.leaf 3301421760)) (.node 3491888400 (.leaf 3375492120) (.leaf 3543620080))) (.node 3943779840 (.node 3724680960 (.leaf 3666482820) (.leaf 3924217440)) (.node 4011194880 (.leaf 3957473520) (.leaf 4035071040))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4655851200 (.node 4440965760 (.node 4241997760 (.node 4226080320 (.leaf 4118637600) .empty) (.leaf 4333523040)) (.node 4613525280 (.leaf 4548408480) (.leaf 4617052440))) (.node 5069704640 (.node 4801346550 (.leaf 4763293920) (.leaf 4862777920)) (.node 5276631360 (.leaf 5121436320) (.leaf 5354228880))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4092248160 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2793510720 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5936210280 (.node 5645219580 (.node 5483558080 (.node 5431826400 (.leaf 5395309920) .empty) (.leaf 5587021440)) (.node 5897411520 (.leaf 5819814000) (.leaf 5925628800))) (.node 6119118720 (.node 6077111040 (.node 6052606560 (.leaf 5967954720) .empty) (.leaf 6107381280)) (.node 6227200980 (.leaf 6207801600) (.leaf 6518191680))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7558911360 (.node 7255368120 (.node 7071074010 (.node 6983776800 (.leaf 6850752480) .empty) (.leaf 7237732320)) (.node 7294166880 (.leaf 7280058240) (.leaf 7549130160))) (.node 7914947040 (.node 7708020320 (.leaf 7582386240) (.leaf 7759752000)) (.node 8121873760 (.leaf 8031343320) (.leaf 8147739600))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6595789200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8846117280 (.node 8549835840 (.node 8496928440 (.node 8328800480 (.leaf 8280763920) .empty) (.leaf 8535727200)) (.node 8625576960 (.leaf 8574525960) (.leaf 8646580800))) (.node 9049810770 (.node 9010441440 (.leaf 8949580640) (.leaf 9012397680)) (.node 9234104880 (.leaf 9156507360) (.leaf 9311702400))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10398067680 (.node 9893683800 (.node 9744031440 (.node 9710775360 (.leaf 9647958320) .empty) (.leaf 9861939360)) (.node 10184674500 (.leaf 10010080080) (.leaf 10242872640))) (.node 10553262720 (.node 10461971520 (.leaf 10442409120) (.leaf 10475665200)) (.node 10636829280 (.leaf 10610439840) (.leaf 10744272000))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9378214560 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8205937740 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5387484960 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11380969600 (.node 11135244120 (.node 11066600160 (.node 10959157440 (.leaf 10851714720) .empty) (.leaf 11131716960)) (.node 11281485600 (.leaf 11174042880) (.leaf 11319538230))) (.node 11872420560 (.node 11639628000 (.node 11587896320 (.leaf 11388928320) .empty) (.leaf 11794823040)) (.node 11950018080 (.leaf 11905676640) (.leaf 12001749760))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 12637310400 (.node 12454401960 (.node 12415603200 (.node 12338005680 (.leaf 12163411260) .empty) (.leaf 12443820480)) (.node 12570798240 (.leaf 12486146400) (.leaf 12625572960))) (.node 13158905760 (.node 13036383360 (.leaf 12725993280) (.leaf 13113980880)) (.node 13368944160 (.leaf 13298274990) (.leaf 13501968480))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 12105213120 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 14200346160 (.node 14067321840 (.node 13798249920 (.node 13773559800 (.leaf 13755924000) .empty) (.leaf 13812358560)) (.node 14100577920 (.leaf 14077103040) (.leaf 14142148020))) (.node 14640065440 (.node 14277943680 (.leaf 14226212000) (.leaf 14433138720)) (.node 14724129420 (.leaf 14665931280) (.leaf 14798955600))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 15530589360 (.node 15164772480 (.node 15110353440 (.node 15092717640 (.leaf 15068027520) .empty) (.leaf 15143768640)) (.node 15497333280 (.leaf 15364308960) (.leaf 15528633120))) (.node 15896406240 (.node 15752296560 (.leaf 15568002450) (.leaf 15829894080)) (.node 16166150000 (.leaf 16140284160) (.leaf 16228967040))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 15053918880 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 13701504960 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 16993856880 (.node 16702866180 (.node 16528271760 (.node 16411875480 (.leaf 16380131040) .empty) (.leaf 16644668040)) (.node 16916259360 (.leaf 16761064320) (.leaf 16960600800))) (.node 17369906400 (.node 17262463680 (.leaf 17071454400) (.leaf 17278381120)) (.node 17584791840 (.leaf 17477349120) (.leaf 17692234560))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 18423868320 (.node 18106088000 (.node 17907120000 (.node 17899161280 (.leaf 17837729910) .empty) (.leaf 18014562720)) (.node 18313014720 (.leaf 18157819680) (.leaf 18390612240))) (.node 18681602940 (.node 18519941440 (.leaf 18468209760) (.leaf 18623404800)) (.node 18933794880 (.leaf 18856197360) (.leaf 18962012160))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 17799677280 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 19677097440 (.node 19218319120 (.node 19143764640 (.node 19088989920 (.leaf 19004338080) .empty) (.leaf 19155502080)) (.node 19554575040 (.leaf 19244184960) (.leaf 19632172560))) (.node 20020160160 (.node 19853879760 (.leaf 19816466670) (.leaf 19887135840)) (.node 20274115680 (.leaf 20219696640) (.leaf 20291751480))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 42213050880 (.node 20718537840 (.node 20595294720 (.node 20585513520 (.leaf 20330550240) .empty) (.leaf 20660339700)) (.node 20951330400 (.leaf 20744403680) (.leaf 42193651500))) (.node 42452897760 (.node 42343741440 (.leaf 42301733760) (.leaf 42368245920)) (.node 42495223680 (.leaf 42484642200) (.leaf 42523440960))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 20316441600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 18972593640 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 16240704480 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10760189440 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 43619505930 (.node 43033367520 (.node 42989026080 (.node 42937294400 (.leaf 42775632900) .empty) (.leaf 43025542560)) (.node 43299416160 (.leaf 43144221120) (.leaf 43351147840))) (.node 43979886720 (.node 43807327200 (.node 43803800040 (.leaf 43765001280) .empty) (.leaf 43872444000)) (.node 44194772160 (.leaf 44087329440) (.leaf 44302214880))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 44877232400 (.node 44696171520 (.node 44496635040 (.node 44477072640 (.leaf 44463378960) .empty) (.leaf 44517100320)) (.node 44829195840 (.leaf 44754369660) (.leaf 44851366560))) (.node 45077104800 (.node 44928964080 (.leaf 44892207360) (.leaf 45045360360)) (.node 45122957880 (.leaf 45119430720) (.leaf 45161756640))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 44409657600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 46092926880 (.node 45782536800 (.node 45627341760 (.node 45598242690 (.leaf 45560829600) .empty) (.leaf 45704939280)) (.node 45928602720 (.leaf 45926646480) (.leaf 45989463520))) (.node 46431534240 (.node 46389208320 (.leaf 46292463360) (.leaf 46403316960)) (.node 46558512000 (.leaf 46442115720) (.leaf 46610243680))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 47179292160 (.node 46817170400 (.node 46733106420 (.node 46658280240 (.leaf 46640674080) .empty) (.leaf 46791304560)) (.node 47024097120 (.leaf 46877070240) (.leaf 47101694640))) (.node 47644877280 (.node 47356657920 (.leaf 47231023840) (.leaf 47489682240)) (.node 47701311840 (.leaf 47683676040) (.leaf 47867970150))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 46625024160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 45195012720 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 48819925440 (.node 48420852480 (.node 48092204160 (.node 48088291680 (.leaf 47955267360) .empty) (.leaf 48343254960)) (.node 48711843180 (.leaf 48653645040) (.leaf 48731242560))) (.node 49119230160 (.node 49013415360 (.node 49002833880 (.leaf 48886437600) .empty) (.leaf 49041632640)) (.node 49425536160 (.leaf 49293824580) (.leaf 49455486080))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 50390635680 (.node 50137697610 (.node 49817607840 (.node 49662412800 (.leaf 49551559200) .empty) (.leaf 49869339520)) (.node 50321991720 (.leaf 50283192960) (.leaf 50325518880))) (.node 50615753760 (.node 50593583040 (.leaf 50498078400) (.leaf 50605521120)) (.node 50820406560 (.leaf 50712963840) (.leaf 50927849280))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 49543734240 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 51369558240 (.node 51142734720 (.node 51035292000 (.node 51014826720 (.leaf 50995264320) .empty) (.leaf 51097966920)) (.node 51272561340 (.leaf 51214363200) (.leaf 51347387520))) (.node 51595296480 (.node 51410399040 (.leaf 51395424080) (.leaf 51563552040)) (.node 51641149560 (.leaf 51637622400) (.leaf 51679948320))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 52444838160 (.node 52145533440 (.node 52093801760 (.node 52079021280 (.leaf 51713204400) .empty) (.leaf 52116434370)) (.node 52300728480 (.leaf 52223130960) (.leaf 52411582080))) (.node 52810655040 (.node 52611118560 (.leaf 52507655200) (.leaf 52714581920)) (.node 52921508640 (.leaf 52907400000) (.leaf 52949725920))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 51707335680 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 50981570640 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 47929401520 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 53697483840 (.node 53309496240 (.node 53158865760 (.node 53143215840 (.leaf 53076703680) .empty) (.leaf 53251298100)) (.node 53542288800 (.leaf 53335362080) (.leaf 53619886320))) (.node 54219503520 (.node 54007873920 (.node 53958864960 (.leaf 53874849600) .empty) (.leaf 54201867720)) (.node 54386161830 (.leaf 54261829440) (.leaf 54447593200))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 55521025560 (.node 55171836720 (.node 54861446640 (.node 54610395840 (.leaf 54606483360) .empty) (.leaf 54939044160)) (.node 55338117120 (.leaf 55230034860) (.leaf 55404629280))) (.node 55943727840 (.node 55559824320 (.leaf 55531607040) (.leaf 55637421840)) (.node 56061925920 (.leaf 55973677760) (.leaf 56069750880))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 54473459040 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 57016270080 (.node 56773997280 (.node 56387531200 (.node 56364898590 (.leaf 56335799520) .empty) (.leaf 56768128560)) (.node 56840183400 (.leaf 56801384640) (.leaf 56843710560))) (.node 57208771620 (.node 57123712800 (.leaf 57111774720) (.leaf 57133945440)) (.node 57266969760 (.leaf 57231155520) (.leaf 57338598240))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 58113488160 (.node 57768369120 (.node 57660926400 (.node 57553483680 (.leaf 57499762320) .empty) (.leaf 57732554880)) (.node 57865579200 (.leaf 57790753020) (.leaf 57887749920))) (.node 58225527360 (.node 58159341240 (.leaf 58155814080) (.leaf 58198140000)) (.node 58492193760 (.leaf 58231396080) (.leaf 58597212960))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 57446040960 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 56180604480 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 59439700320 (.node 58963029840 (.node 58818920160 (.node 58663725120 (.leaf 58634626050) .empty) (.leaf 58929773760)) (.node 59232773600 (.leaf 59025846880) (.leaf 59425591680))) (.node 59661407520 (.node 59478499080 (.leaf 59467917600) (.leaf 59594895360)) (.node 59711291640 (.leaf 59677057440) (.leaf 59769489780))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 60780021120 (.node 60393041280 (.node 60138078000 (.node 60060480480 (.leaf 59853553760) .empty) (.leaf 60215675520)) (.node 60526065600 (.leaf 60477056640) (.leaf 60737695200))) (.node 61124675040 (.node 60965784880 (.leaf 60904353510) (.leaf 60991650720)) (.node 61379638320 (.leaf 61128587520) (.leaf 61457235840))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 59827687920 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 62092124640 (.node 61922820960 (.node 61840658880 (.node 61748226540 (.leaf 61690028400) .empty) (.leaf 61856308800)) (.node 62049798720 (.leaf 62039217240) (.leaf 62078016000))) (.node 62587942560 (.node 62284942720 (.leaf 62155613520) (.leaf 62491869440)) (.node 62853991200 (.leaf 62698796160) (.leaf 62883090270))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 63641904480 (.node 63319576320 (.node 63286320240 (.node 63025522560 (.leaf 62920503360) .empty) (.leaf 63292188960)) (.node 63361902240 (.leaf 63358375080) (.leaf 63629966400))) (.node 63785161440 (.node 63726963300 (.leaf 63652137120) (.leaf 63749347200)) (.node 63964232640 (.leaf 63856789920) (.leaf 64017954000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 62905722880 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 61664162560 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 58611993440 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 52960307400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 42601038480 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 37 14 20951330400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (14 * (maximumGapScale / 10) : ℕ) 17692234560 =
      [0, 2327925600, 2327925600, 3724680960, 3724680960, 7449361920, 7449361920, 13967553600, 13967553600, 34918884000, 34918884000, 37712394720, 37712394720, 49352022720, 49352022720, 60991650720, 60991650720, 65181916800, 65181916800, 80546225760, 80546225760] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 14 17692234560 = 20951330400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 37 14 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 37 14 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 37 14 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 37 14 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 37 14 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 37 14 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 37 14 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 37 14 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 37 14 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 37 14 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 37 14 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 37 14 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 37 14 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 37 14 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 37 14 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 37 14 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 37 14 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 37 14 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 37 14 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 37 14 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 37 14 20 phases = true := by
  decide +kernel

theorem exactSample_37_14 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((14 : ℕ) : ℝ)/10) =
      ((20951330400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 37 14 (by decide) 20951330400 17692234560 phases ?_ phasesBound witnessGap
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
