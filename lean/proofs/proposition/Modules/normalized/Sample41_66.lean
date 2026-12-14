import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 775975200 (.node 387987600 (.node 258658400 (.node 232792560 (.leaf 27387360) .empty) (.leaf 328648320)) (.node 672511840 (.leaf 393956640) (.leaf 737176440))) (.node 1345023680 (.node 1130706720 (.node 1105764660 (.leaf 931170240) .empty) (.leaf 1330243200)) (.node 1454953500 (.leaf 1396755360) (.leaf 1474352880))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2370251520 (.node 1862340480 (.node 1758877120 (.node 1754897760 (.leaf 1650710880) .empty) (.leaf 1823541720)) (.node 2017535520 (.leaf 2007835830) (.leaf 2327925600))) (.node 2793510720 (.node 2683961280 (.leaf 2560718160) (.leaf 2760254640)) (.node 2860022880 (.leaf 2845242400) (.leaf 2909907000))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1529779680 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3653052480 (.node 3103900800 (.node 3059559360 (.node 2985222240 (.leaf 2959791120) .empty) (.leaf 3089792160)) (.node 3259095840 (.leaf 3115838880) (.leaf 3491888400))) (.node 3931607680 (.node 3811978170 (.leaf 3809332800) (.leaf 3871707840)) (.node 4035071040 (.leaf 3996272280) (.leaf 4190266080))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4714049340 (.node 4474790320 (.node 4423058640 (.node 4389802560 (.leaf 4364860500) .empty) (.leaf 4459815360)) (.node 4528873440 (.leaf 4476780000) (.leaf 4589339040))) (.node 5017972960 (.node 4966241280 (.leaf 4788875520) (.leaf 5013993600)) (.node 5121436320 (.leaf 5082637560) (.leaf 5431826400))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4345461120 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2948705760 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6218886960 (.node 5943057120 (.node 5641796160 (.node 5629347360 (.leaf 5587021440) .empty) (.leaf 5837721120)) (.node 6104338240 (.leaf 6052606560) (.leaf 6169002840))) (.node 6518191680 (.node 6374934720 (.node 6348888000 (.leaf 6318655200) .empty) (.leaf 6418423440)) (.node 6750984240 (.leaf 6647520880) (.leaf 6983776800))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7848434880 (.node 7604556960 (.node 7190703520 (.node 7138971840 (.leaf 7071074010) .empty) (.leaf 7255368120)) (.node 7735875840 (.leaf 7682154480) (.leaf 7787969280))) (.node 8247507840 (.node 8047971360 (.leaf 7973145180) (.leaf 8225337120)) (.node 8298370080 (.leaf 8277068800) (.leaf 8322334020))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7068428640 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9311702400 (.node 8846117280 (.node 8613324720 (.node 8599631040 (.leaf 8507509920) .empty) (.leaf 8690922240)) (.node 8895126240 (.leaf 8875216350) (.leaf 9096816960))) (.node 9577751040 (.node 9428098680 (.leaf 9363434080) (.leaf 9483233760)) (.node 9777287520 (.leaf 9677519280) (.leaf 9877055760))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10941250320 (.node 10449799360 (.node 10327524480 (.node 10242872640 (.leaf 10191140960) .empty) (.leaf 10398067680)) (.node 10679358690 (.leaf 10457758080) (.leaf 10863652800))) (.node 11232241020 (.node 11047065120 (.leaf 10994971680) (.leaf 11107530720)) (.node 11277506240 (.leaf 11256204960) (.leaf 11307067200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10126476360 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8380532160 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5561155600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11950018080 (.node 11706140160 (.node 11557465920 (.node 11536164640 (.leaf 11506603680) .empty) (.leaf 11581429860)) (.node 11818699200 (.leaf 11766605760) (.leaf 11872420560))) (.node 12486146400 (.node 12415603200 (.node 12363871520 (.leaf 12355912800) .empty) (.leaf 12454401960)) (.node 13036383360 (.leaf 12570798240) (.leaf 13136151600))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 13938454530 (.node 13501968480 (.node 13385572200 (.node 13235919840 (.leaf 13205687040) .empty) (.leaf 13450236800)) (.node 13912778880 (.leaf 13716853920) (.leaf 13918544640))) (.node 14306160960 (.node 14122748640 (.leaf 13967553600) (.leaf 14214039840)) (.node 14471937480 (.leaf 14433138720) (.leaf 14506652160))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 13179640320 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 15131516400 (.node 14965236000 (.node 14765699520 (.node 14588333760 (.leaf 14566163040) .empty) (.leaf 14840525700)) (.node 15077795040 (.leaf 15025701600) (.leaf 15079784720))) (.node 15622967360 (.node 15209113920 (.leaf 15164772480) (.leaf 15558302760)) (.node 15742596870 (.leaf 15674699040) (.leaf 15745242240))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 16644668040 (.node 16438736160 (.node 16295479200 (.node 16166150000 (.leaf 16062686640) .empty) (.leaf 16395247440)) (.node 16495015680 (.leaf 16464782880) (.leaf 16594783920))) (.node 16870613760 (.node 16709332640 (.leaf 16694552160) (.leaf 16761064320)) (.node 17171874720 (.leaf 16993856880) (.leaf 17184323520))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 15829894080 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 14536602080 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 18099621540 (.node 17731033320 (.node 17537039520 (.node 17381844480 (.leaf 17252515280) .empty) (.leaf 17692234560)) (.node 17799677280 (.leaf 17795697920) (.leaf 18024795360))) (.node 18390612240 (.node 18224331840 (.leaf 18157819680) (.leaf 18336890880)) (.node 18448810380 (.leaf 18423868320) (.leaf 18468209760))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 19321782480 (.node 19001692710 (.node 18882063200 (.node 18817398600 (.leaf 18778599840) .empty) (.leaf 18941963040)) (.node 19160618400 (.leaf 19004338080) (.leaf 19166587440))) (.node 19697832000 (.node 19530070560 (.leaf 19527187680) (.leaf 19554575040)) (.node 19723878720 (.leaf 19709770080) (.leaf 19828448640))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 18623404800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 20443419360 (.node 20020160160 (.node 19953648000 (.node 19903763880 (.leaf 19864965120) .empty) (.leaf 19968428480)) (.node 20252952720 (.leaf 20053416240) (.leaf 20382281920))) (.node 20805835050 (.node 20521559520 (.leaf 20485745280) (.leaf 20796135360)) (.node 20990129160 (.leaf 20951330400) (.leaf 21054793760))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 21882500640 (.node 21468647200 (.node 21358717380 (.node 21339318000 (.leaf 21162960000) .empty) (.leaf 21416915520)) (.node 21682964160 (.leaf 21483427680) (.leaf 21707906220))) (.node 22141159040 (.node 22037695680 (.leaf 21998896920) (.leaf 22076494440)) (.node 22425683280 (.leaf 22419714240) (.leaf 22485022560))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 21058773120 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 19853879760 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 17226649440 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11329237920 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 23312512080 (.node 22982974560 (.node 22786283520 (.node 22609977390 (.leaf 22580878320) .empty) (.leaf 22968865920)) (.node 23162859720 (.leaf 23124060960) (.leaf 23212743840))) (.node 23965381440 (.node 23702515200 (.node 23512048560 (.leaf 23412280320) .empty) (.leaf 23780655360)) (.node 24210426240 (.leaf 24055231200) (.leaf 24422055840))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 25442857440 (.node 24967002060 (.node 24742523520 (.node 24676011360 (.leaf 24598413840) .empty) (.leaf 24942060000)) (.node 25316190900 (.leaf 25141596480) (.leaf 25341132960))) (.node 25839974160 (.node 25678810080 (.leaf 25607181600) (.leaf 25684779120)) (.node 25869073230 (.leaf 25861137120) (.leaf 26072766720))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 24553488960 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 53941361760 (.node 53697483840 (.node 26671376160 (.node 26502537600 (.leaf 26421955560) .empty) (.leaf 26771144400)) (.node 53852678880 (.leaf 53711592480) (.leaf 53891477640))) (.node 54105891840 (.node 54007873920 (.leaf 53956142240) (.leaf 54041130000)) (.node 54240666480 (.leaf 54140898240) (.leaf 54369995680))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 55150673760 (.node 54793548810 (.node 54693999360 (.node 54509273280 (.leaf 54473459040) .empty) (.leaf 54783849120)) (.node 54977842920 (.leaf 54939044160) (.leaf 55046486880))) (.node 55670677920 (.node 55404629280 (.leaf 55327031760) (.leaf 55471141440)) (.node 55870214400 (.leaf 55695619980) (.leaf 56044808820))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 54431133120 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 26227961760 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 56801384640 (.node 56472736320 (.node 56407428000 (.node 56335799520 (.leaf 56171475360) .empty) (.leaf 56413397040)) (.node 56589755040 (.leaf 56568592080) (.leaf 56597691150))) (.node 57399994080 (.node 57231155520 (.node 57150573480 (.leaf 56956579680) .empty) (.leaf 57300225840)) (.node 57599530560 (.leaf 57499762320) (.leaf 57690228960))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 58929773760 (.node 58409769600 (.node 58198140000 (.node 58042944960 (.leaf 57848951160) .empty) (.leaf 58401833490)) (.node 58663725120 (.leaf 58586127600) (.leaf 58828049280))) (.node 59328846720 (.node 59129310240 (.leaf 58954715820) (.leaf 59303904660)) (.node 59672492880 (.leaf 59594895360) (.leaf 59717417760))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 57768369120 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 61108047000 (.node 60568391520 (.node 60215675520 (.node 60176876760 (.leaf 60060480480) .empty) (.leaf 60490251360)) (.node 60858626400 (.leaf 60758858160) (.leaf 60958394640))) (.node 61785884160 (.node 61660929330 (.leaf 61302040800) (.leaf 61690028400)) (.node 61851192480 (.leaf 61845223440) (.leaf 62087145120))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 63107946720 (.node 62787479040 (.node 62563000500 (.node 62388406080 (.leaf 62233211040) .empty) (.leaf 62587942560)) (.node 62853991200 (.leaf 62802259520) (.leaf 62931588720))) (.node 63319576320 (.node 63216112960 (.leaf 63212133600) (.leaf 63280777560)) (.node 63474771360 (.leaf 63465071670) (.leaf 63749347200))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 62194412280 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 59848850880 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 56069750880 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 64317258720 (.node 64152728640 (.node 64017954000 (.node 63888624800 (.leaf 63827487360) .empty) (.leaf 64117722240)) (.node 64250746560 (.leaf 64217490480) (.leaf 64302478240))) (.node 64547028000 (.node 64417026960 (.node 64405941600 (.leaf 64367142840) .empty) (.leaf 64442458080)) (.node 64573074720 (.leaf 64561136640) (.leaf 64716331680))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 65492306880 (.node 65110288320 (.node 64974990080 (.node 64949124240 (.leaf 64743719040) .empty) (.leaf 65104319280)) (.node 65388843520 (.leaf 65266568640) (.leaf 65453508120))) (.node 65880294480 (.node 65822096340 (.leaf 65647501920) (.leaf 65847038400)) (.node 66113087040 (.leaf 66046574880) (.leaf 66171285180))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 64740836160 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 66889062240 (.node 66539873400 (.node 66471229440 (.node 66367042560 (.leaf 66246111360) .empty) (.leaf 66475208800)) (.node 66724167510 (.leaf 66578672160) (.leaf 66733867200))) (.node 67400292960 (.node 67086583200 (.leaf 67044257280) (.leaf 67277049840)) (.node 67561574080 (.leaf 67509842400) (.leaf 67576354560))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 68104756720 (.node 67806123840 (.node 67701553920 (.node 67676122800 (.leaf 67665037440) .empty) (.leaf 67775891040)) (.node 67832170560 (.leaf 67820232480) (.leaf 67975427520))) (.node 68596207680 (.node 68525664480 (.leaf 68208220080) (.leaf 68528309850)) (.node 68712603960 (.leaf 68647939360) (.leaf 68906597760))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 67626238680 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 66190684560 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 69430381020 (.node 69191122000 (.node 69139390320 (.node 69106134240 (.leaf 69081192180) .empty) (.leaf 69176147040)) (.node 69245205120 (.leaf 69193111680) (.leaf 69305670720))) (.node 69721371720 (.node 69682572960 (.leaf 69505207200) (.leaf 69704743680)) (.node 69734304640 (.leaf 69730325280) (.leaf 69764254560))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 70768938240 (.node 70303353120 (.node 70148158080 (.node 70056866880 (.leaf 69837768000) .empty) (.leaf 70277487280)) (.node 70358127840 (.leaf 70332452190) (.leaf 70554052800))) (.node 71034986880 (.node 70885334520 (.leaf 70820669920) (.leaf 70935218640)) (.node 71091266400 (.leaf 71065219680) (.leaf 71134755120))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 69798969240 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 72504300960 (.node 71914993920 (.node 71855303520 (.node 71784760320 (.leaf 71700108480) .empty) (.leaf 71907035200)) (.node 72398486160 (.leaf 72320888640) (.leaf 72452207520))) (.node 72941668800 (.node 72689476860 (.leaf 72564766560) (.leaf 72764303040)) (.node 72993400480 (.leaf 72963839520) (.leaf 73014701760))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 73821107360 (.node 73407253920 (.node 73315962720 (.node 73223841600 (.leaf 73096863840) .empty) (.leaf 73329656400)) (.node 73591548030 (.leaf 73562448960) (.leaf 73813148640))) (.node 74144430360 (.node 74028034080 (.leaf 73943382240) (.leaf 74079765760)) (.node 74393850960 (.leaf 74199565440) (.leaf 74493619200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 73038665700 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 71234523360 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 69061792800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 63785161440 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 22555012480 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 41 66 21416915520) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (41 * maximumGapScale : ℕ) 21
      (66 * (maximumGapScale / 10) : ℕ) 56568592080 =
      [0, 232792560, 1163962800, 5121436320, 8613324720, 14433138720, 16295479200, 16761064320, 23512048560, 29331862560, 38410772400, 59827687920, 59827687920, 61922820960, 67509842400, 72165693600, 73795241520, 84969284400, 91254683520, 91953061200, 93117024000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 41 66 56568592080 = 21416915520 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 41 66 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 41 66 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 41 66 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 41 66 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 41 66 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 41 66 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 41 66 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 41 66 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 41 66 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 41 66 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 41 66 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 41 66 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 41 66 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 41 66 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 41 66 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 41 66 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 41 66 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 41 66 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 41 66 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 41 66 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 41 66 20 phases = true := by
  decide +kernel

theorem exactSample_41_66 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((66 : ℕ) : ℝ)/10) =
      ((21416915520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 41 66 (by decide) 21416915520 56568592080 phases ?_ phasesBound witnessGap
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
