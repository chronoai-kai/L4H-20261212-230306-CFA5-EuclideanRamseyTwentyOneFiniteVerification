import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 820900080 (.node 543182640 (.node 232792560 (.node 181060880 (.leaf 63488880) .empty) (.leaf 465585120)) (.node 698377680 (.leaf 631865520) (.leaf 750109360))) (.node 1034633600 (.node 931170240 (.leaf 864658080) (.leaf 1008767760)) (.node 1163962800 (.leaf 1047566520) (.leaf 1206288720))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1888206320 (.node 1551950400 (.node 1396755360 (.leaf 1319157840) (.leaf 1430011440)) (.node 1629547920 (.leaf 1571349780) (.leaf 1662804000))) (.node 2172730560 (.node 2061876960 (.leaf 1895596560) (.leaf 2095133040)) (.node 2349088560 (.leaf 2327925600) (.leaf 2460949920))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1263731040 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3099816720 (.node 2793510720 (.node 2690047360 (.node 2687695920 (.leaf 2677114440) .empty) (.leaf 2693742480)) (.node 2922839920 (.leaf 2860022880) (.leaf 3026303280))) (.node 3348631440 (.node 3277002960 (.leaf 3259095840) (.leaf 3312817200)) (.node 3420259920 (.leaf 3384445680) (.leaf 3456074160))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4190266080 (.node 3782879100 (.node 3724680960 (.leaf 3527702640) (.leaf 3776412640)) (.node 3830495760 (.leaf 3802278480) (.leaf 4060936880))) (.node 4345461120 (.node 4290034320 (.leaf 4267863600) (.leaf 4306662360)) (.node 4629985360 (.leaf 4423058640) (.leaf 4634688240))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3491888400 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2638315680 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5470625160 (.node 5088180240 (.node 4986661680 (.node 4973295600 (.leaf 4888643760) .empty) (.leaf 5043838800)) (.node 5199033840 (.leaf 5121436320) (.leaf 5431826400))) (.node 5886326160 (.node 5777488080 (.leaf 5664618960) (.leaf 5819814000)) (.node 5994408420 (.leaf 5975009040) (.leaf 6116095440))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6917264640 (.node 6595789200 (.node 6285399120 (.leaf 6233667440) (.leaf 6518191680)) (.node 6750984240 (.leaf 6684472080) (.leaf 6802715920))) (.node 7100173080 (.node 7061374320 (.leaf 6983776800) (.leaf 7087240160)) (.node 7258895280 (.leaf 7216569360) (.leaf 7265578320))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6119118720 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8114483520 (.node 7682154480 (.node 7604556960 (.leaf 7371764400) (.leaf 7623956340)) (.node 7940812880 (.leaf 7715410560) (.leaf 7948203120))) (.node 8380532160 (.node 8173605440 (.leaf 8147739600) (.leaf 8225337120)) (.node 8513556480 (.leaf 8401695120) (.leaf 8690922240))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9365423760 (.node 8975446480 (.node 8768519760 (.leaf 8746349040) (.leaf 8846117280)) (.node 9152423280 (.leaf 9078909840) (.leaf 9311702400))) (.node 9508680720 (.node 9437052240 (.leaf 9401238000) (.leaf 9472866480)) (.node 9580309200 (.leaf 9544494960) (.leaf 9616123440))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8729721000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7316337600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4655851200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 10359268920 (.node 10113543440 (.node 9854885040 (.node 9835485660 (.leaf 9829019200) .empty) (.leaf 9883102320)) (.node 10320470160 (.leaf 10242872640) (.leaf 10342640880))) (.node 10687294800 (.node 10475665200 (.leaf 10398067680) (.leaf 10682591920)) (.node 10941250320 (.leaf 10708457760) (.leaf 11025902160))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 11772652320 (.node 11431339920 (.node 11174042880 (.leaf 11140786800) (.leaf 11251640400)) (.node 11484432960 (.leaf 11465033580) (.leaf 11717225520))) (.node 11988816840 (.node 11872420560 (.leaf 11830094640) (.leaf 11938932720)) (.node 12105213120 (.leaf 12027615600) (.leaf 12168702000))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 11096445360 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 12972894480 (.node 12648395760 (.node 12338005680 (.leaf 12286274000) (.leaf 12570798240)) (.node 12855322480 (.leaf 12737078640) (.leaf 12969871200))) (.node 13202663760 (.node 13113980880 (.leaf 13036383360) (.leaf 13152779640)) (.node 13311501840 (.leaf 13269175920) (.leaf 13318184880))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 14167090080 (.node 13734761040 (.node 13657163520 (.leaf 13424370960) (.leaf 13676562900)) (.node 14000809680 (.leaf 13768017120) (.leaf 14045151120))) (.node 14454301680 (.node 14226212000 (.leaf 14200346160) (.leaf 14433138720)) (.node 14743528800 (.leaf 14665931280) (.leaf 14782327560))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 13368944160 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 12171725280 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 15597101520 (.node 15453844560 (.node 15028053040 (.node 14898723840 (.leaf 14821126320) .empty) (.leaf 15364308960)) (.node 15525473040 (.leaf 15489658800) (.leaf 15561287280))) (.node 15829894080 (.node 15668730000 (.leaf 15632915760) (.leaf 15704544240)) (.node 15888092220 (.leaf 15881625760) (.leaf 16166150000))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 16761064320 (.node 16450674240 (.node 16395247440 (.leaf 16373076720) (.leaf 16411875480)) (.node 16735198480 (.leaf 16528271760) (.leaf 16739901360))) (.node 17149051920 (.node 16993856880 (.leaf 16967991040) (.leaf 17078508720)) (.node 17226649440 (.leaf 17193393360) (.leaf 17304246960))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 16295479200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 17991539280 (.node 17769832080 (.node 17517640140 (.leaf 17483946480) (.leaf 17537039520)) (.node 17882701200 (.leaf 17825258880) (.leaf 17925027120))) (.node 18221308560 (.node 18080222160 (.leaf 18041423400) (.leaf 18157819680)) (.node 18338880560 (.leaf 18224331840) (.leaf 18390612240))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 38100382320 (.node 37479602160 (.node 37324407120 (.leaf 37305007740) (.leaf 37413090000)) (.node 37828791000 (.leaf 37634797200) (.leaf 37867589760))) (.node 38312754480 (.node 38211235920 (.leaf 38177979840) (.leaf 38255577360)) (.node 38410772400 (.leaf 38326120560) (.leaf 38643564960))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 18623404800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 17426185920 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 14798955600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 9777287520 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 39497137680 (.node 39009381840 (.node 38953955040 (.node 38876357520 (.leaf 38669430800) .empty) (.leaf 38992753800)) (.node 39238479280 (.leaf 39031552560) (.leaf 39468920400))) (.node 39879156240 (.node 39807527760 (.leaf 39516537060) (.leaf 39843342000)) (.node 39950784720 (.leaf 39914970480) (.leaf 39986598960))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 40591671120 (.node 40428307920 (.node 40058227440 (.leaf 40040320320) (.leaf 40273112880)) (.node 40505905440 (.leaf 40439393280) (.leaf 40583502960))) (.node 40622301720 (.node 40609368800 (.leaf 40605673680) (.leaf 40611720240)) (.node 40950327600 (.leaf 40838466240) (.leaf 40971490560))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 40022413200 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 41754520080 (.node 41411209840 (.node 41204283120 (.leaf 41146084980) (.leaf 41237539200)) (.node 41669868240 (.leaf 41636612160) (.leaf 41747465760))) (.node 42035685120 (.node 41902660800 (.leaf 41869404720) (.leaf 41980258320)) (.node 42135453360 (.leaf 42093127440) (.leaf 42213050880))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 42756233520 (.node 42478516080 (.node 42368245920 (.leaf 42264782560) (.leaf 42434758080)) (.node 42601038480 (.leaf 42549306800) (.leaf 42667550640))) (.node 43299416160 (.node 43118355280 (.leaf 42833831040) (.leaf 43235927280)) (.node 43357614300 (.leaf 43351147840) (.leaf 43377013680))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 42251849640 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 41126685600 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 44308183920 (.node 43920196320 (.node 43765001280 (.node 43687403760 (.leaf 43532208720) .empty) (.leaf 43881397560)) (.node 44230586400 (.leaf 44152988880) (.leaf 44263842480))) (.node 44722037360 (.node 44463378960 (.leaf 44378727120) (.leaf 44696171520)) (.node 44928964080 (.leaf 44757432720) (.leaf 45006561600))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 45860134320 (.node 45549744240 (.node 45291085840 (.leaf 45061988400) (.leaf 45521526960)) (.node 45693853920 (.leaf 45569143620) (.leaf 45704939280))) (.node 46003391280 (.node 45931762800 (.leaf 45895948560) (.leaf 45967577040)) (.node 46075019760 (.leaf 46039205520) (.leaf 46092926880))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 45045360360 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 46658280240 (.node 46491999840 (.node 46325719440 (.leaf 46146648240) (.leaf 46480914480)) (.node 46636109520 (.leaf 46558512000) (.leaf 46644277680))) (.node 46791304560 (.node 46664326800 (.leaf 46661975360) (.leaf 46674908280)) (.node 46894767920 (.leaf 46891072800) (.leaf 47002934160))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 47748340640 (.node 47290145760 (.node 47198691540 (.leaf 47179292160) (.leaf 47256889680)) (.node 47689218720 (.leaf 47463816400) (.leaf 47722474800))) (.node 47955267360 (.node 47807126640 (.leaf 47800072320) (.leaf 47922011280)) (.node 48088291680 (.leaf 48032864880) (.leaf 48145734000))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 47123865360 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 46110834000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 43465696560 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 48923194320 (.node 48653645040 (.node 48420852480 (.node 48304456200 (.leaf 48265657440) .empty) (.leaf 48601913360)) (.node 48808840080 (.leaf 48720157200) (.leaf 48886437600))) (.node 49403754400 (.node 49288533840 (.leaf 48949926480) (.leaf 49352022720)) (.node 49429620240 (.leaf 49410220860) (.leaf 49518303120))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 50515985520 (.node 50205595440 (.node 49934004120 (.leaf 49817607840) (.leaf 49972802880)) (.node 50316449040 (.leaf 50283192960) (.leaf 50431333680))) (.node 50981570640 (.node 50774643920 (.leaf 50748778080) (.leaf 50810039280)) (.node 51059168160 (.leaf 51039768780) (.leaf 51114594960))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 49584815280 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 51757545840 (.node 51574133520 (.node 51447155760 (.leaf 51347387520) (.leaf 51563552040)) (.node 51679948320 (.leaf 51602350800) (.leaf 51746460480))) (.node 52055997840 (.node 51984369360 (.leaf 51912740880) (.leaf 52020183600)) (.node 52127626320 (.leaf 52091812080) (.leaf 52145533440))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 52716933360 (.node 52533521040 (.node 52235069040 (.leaf 52199254800) (.leaf 52378326000)) (.node 52611118560 (.leaf 52544606400) (.leaf 52688716080))) (.node 52947374480 (.node 52843911120 (.leaf 52727514840) (.leaf 52943679360)) (.node 53088955920 (.leaf 53055540720) (.leaf 53176471920))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 52163440560 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 51343692400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 53974617840 (.node 53741825280 (.node 53342752320 (.node 53309496240 (.leaf 53251298100) .empty) (.leaf 53516422960)) (.node 53800947200 (.leaf 53775081360) (.leaf 53859733200))) (.node 54240666480 (.node 54085471440 (.leaf 54007873920) (.leaf 54198340560)) (.node 54357062760 (.leaf 54318264000) (.leaf 54473459040))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 55404629280 (.node 54939044160 (.node 54772763760 (.leaf 54706251600) (.leaf 54861446640)) (.node 55002533040 (.leaf 54975800880) (.leaf 55341140400))) (.node 55637421840 (.node 55462827420 (.leaf 55456360960) (.leaf 55570909680)) (.node 55870214400 (.leaf 55689153520) (.leaf 55986610680))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 54654519920 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 56568592080 (.node 56335799520 (.node 56145332880 (.leaf 56103006960) (.leaf 56258202000)) (.node 56483940240 (.leaf 56369055600) (.leaf 56542726240))) (.node 57034177200 (.node 56827250480 (.leaf 56801384640) (.leaf 57000921120)) (.node 57111774720 (.leaf 57092375340) (.leaf 57167201520))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 57799067040 (.node 57616158600 (.node 57399994080 (.leaf 57396298960) (.leaf 57499762320)) (.node 57654957360 (.leaf 57626740080) (.leaf 57732554880))) (.node 58108604400 (.node 57965347440 (.leaf 57810152400) (.leaf 58072790160)) (.node 58180232880 (.leaf 58144418640) (.leaf 58198140000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 57254717520 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 56025409440 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 53231898720 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 48188059920 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 38664727920 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 34 13 18623404800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (34 * maximumGapScale : ℕ) 21
      (13 * (maximumGapScale / 10) : ℕ) 9544494960 =
      [0, 3724680960, 3724680960, 22348085760, 22348085760, 23279256000, 23279256000, 34918884000, 34918884000, 46558512000, 46558512000, 47955267360, 64716331680, 64716331680, 66578672160, 71234523360, 71234523360, 71700108480, 71700108480, 76821544800, 76821544800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 34 13 9544494960 = 18623404800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 34 13 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 34 13 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 34 13 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 34 13 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 34 13 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 34 13 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 34 13 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 34 13 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 34 13 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 34 13 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 34 13 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 34 13 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 34 13 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 34 13 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 34 13 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 34 13 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 34 13 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 34 13 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 34 13 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 34 13 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 34 13 20 phases = true := by
  decide +kernel

theorem exactSample_34_13 :
    ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((13 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 34 13 (by decide) 18623404800 9544494960 phases ?_ phasesBound witnessGap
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
