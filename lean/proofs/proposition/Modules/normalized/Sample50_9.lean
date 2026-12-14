import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 770006160 (.node 465585120 (.node 232792560 (.node 196978320 (.leaf 77597520) .empty) (.leaf 317444400)) (.node 640179540 (.leaf 529074000) (.leaf 698377680))) (.node 1563035760 (.node 1343034000 (.node 1273512240 (.leaf 1086365280) .empty) (.leaf 1396755360)) (.node 1745944200 (.leaf 1696060080) (.leaf 1829084400))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2851708860 (.node 2560718160 (.node 2405523120 (.node 2327925600 (.leaf 1962108720) .empty) (.leaf 2518392240)) (.node 2730021840 (.leaf 2638315680) (.leaf 2819376560))) (.node 3543620080 (.node 3181498320 (.leaf 3075312240) (.leaf 3362559200)) (.node 3791193120 (.leaf 3724680960) (.leaf 3857705280))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1939938000 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4719340080 (.node 4387244400 (.node 3957473520 (.node 3930086160 (.leaf 3924217440) .empty) (.leaf 4267863600)) (.node 4507710480 (.leaf 4423058640) (.leaf 4655851200))) (.node 5011166160 (.node 4888643760 (.leaf 4830445620) (.leaf 4960272240)) (.node 5463778320 (.leaf 5276631360) (.leaf 5533300080))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6362996640 (.node 5936210280 (.node 5753301840 (.node 5703417720 (.leaf 5638753120) .empty) (.leaf 5886326160)) (.node 6106327920 (.leaf 6019350480) (.leaf 6130204080))) (.node 6750984240 (.node 6595789200 (.leaf 6586660080) (.leaf 6708658320)) (.node 6920287920 (.leaf 6828581760) (.leaf 6983776800))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5587021440 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3905741840 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8147739600 (.node 7981459200 (.node 7733886160 (.node 7552825280 (.leaf 7371764400) .empty) (.leaf 7914947040)) (.node 8096007920 (.leaf 8047971360) (.leaf 8120352240))) (.node 8697976560 (.node 8577510480 (.leaf 8458129680) (.leaf 8613324720)) (.node 8909606160 (.leaf 8846117280) (.leaf 9020711700))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9893683800 (.node 9699690000 (.node 9234104880 (.node 9201432240 (.leaf 9150538320) .empty) (.leaf 9466897440)) (.node 9777287520 (.leaf 9723566160) (.leaf 9829019200))) (.node 10209616560 (.node 10076592240 (.leaf 9943567920) (.leaf 10126476360)) (.node 10320470160 (.leaf 10296594000) (.leaf 10475665200))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9078909840 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11872420560 (.node 11110554000 (.node 10898924400 (.node 10786055280 (.leaf 10776926160) .empty) (.leaf 10941250320)) (.node 11174042880 (.leaf 11137286160) (.leaf 11562030480))) (.node 12171725280 (.node 12038700960 (.leaf 11924152240) (.leaf 12105213120)) (.node 12286274000 (.leaf 12238237440) (.leaf 12310618320))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13424370960 (.node 13210977780 (.node 13036383360 (.node 12803590800 (.leaf 12648395760) .empty) (.leaf 13099872240)) (.node 13311501840 (.leaf 13269175920) (.leaf 13340804400))) (.node 13913832240 (.node 13657163520 (.leaf 13433500080) (.leaf 13889956080)) (.node 14000809680 (.leaf 13967553600) (.leaf 14019285280))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12338005680 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10553262720 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7009642640 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14976321360 (.node 14486860080 (.node 14316742440 (.node 14266858320 (.leaf 14133834000) .empty) (.leaf 14399882640)) (.node 14743528800 (.leaf 14510736240) (.leaf 14967192240))) (.node 15189714540 (.node 15089190480 (.leaf 15059887920) (.leaf 15131516400)) (.node 15327552240 (.leaf 15300820080) (.leaf 15364308960))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 32923519200 (.node 32823750960 (.node 16228967040 (.node 16114418320 (.leaf 16062686640) .empty) (.leaf 16295479200)) (.node 32857007040 (.leaf 32851138320) (.leaf 32875482640))) (.node 33056543520 (.node 32978946000 (.leaf 32967007920) (.leaf 32990031360)) (.node 33418665280 (.leaf 33237604400) (.leaf 33599726160))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 15752296560 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 34453298880 (.node 34142908800 (.node 33961847920 (.node 33929515620 (.leaf 33754921200) .empty) (.leaf 33974020080)) (.node 34262832240 (.leaf 34220506320) (.leaf 34375701360))) (.node 34819115760 (.node 34686091440 (.leaf 34474461840) (.leaf 34802487720)) (.node 35035280280 (.leaf 34952140080) (.leaf 35085164400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 36315639360 (.node 35694859200 (.node 35507712240 (.node 35438190480 (.leaf 35384469120) .empty) (.leaf 35641766160)) (.node 36082846800 (.leaf 36011218320) (.leaf 36252150480))) (.node 36781224480 (.node 36548431920 (.leaf 36463780080) (.leaf 36584246160)) (.node 37014017040 (.leaf 36980760960) (.leaf 37047273120))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 35218188720 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 33705912240 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 38152114000 (.node 37427870480 (.node 37180297440 (.node 37169212080 (.leaf 37157274000) .empty) (.leaf 37246809600)) (.node 37971053120 (.leaf 37789992240) (.leaf 38119781700))) (.node 38453098320 (.node 38333174880 (.leaf 38164286160) (.leaf 38410772400)) (.node 38565967440 (.leaf 38514235760) (.leaf 38643564960))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 39832032240 (.node 39225546360 (.node 39009381840 (.node 38992753800 (.leaf 38876357520) .empty) (.leaf 39142406160)) (.node 39574735200 (.leaf 39275430480) (.leaf 39697978320))) (.node 40505905440 (.node 40201484400 (.leaf 39885125280) (.leaf 40442416560)) (.node 40738698000 (.leaf 40654046160) (.leaf 40774512240))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 38664727920 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 41618136560 (.node 41304051360 (.node 41204283120 (.node 41171027040 (.leaf 40971490560) .empty) (.leaf 41237539200)) (.node 41359478160 (.leaf 41347540080) (.leaf 41437075680))) (.node 41980258320 (.node 41902660800 (.leaf 41767886160) (.leaf 41920567920)) (.node 42310047780 (.leaf 42161319200) (.leaf 42342380080))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 43183019880 (.node 42756233520 (.node 42643364400 (.node 42601038480 (.leaf 42523440960) .empty) (.leaf 42704501840)) (.node 42854994000 (.leaf 42833831040) (.leaf 43066623600))) (.node 43465696560 (.node 43332672240 (.leaf 43199647920) (.leaf 43415812440)) (.node 44075391360 (.leaf 43765001280) (.leaf 44288784540))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 42354552240 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 40820860080 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 37113785280 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14083949880 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 45294780960 (.node 44964778320 (.node 44844312240 (.node 44696171520 (.leaf 44437513120) .empty) (.leaf 44928964080)) (.node 45055941840 (.leaf 45011126160) (.leaf 45161756640))) (.node 45537806160 (.node 45427805280 (.node 45394549200 (.leaf 45361293120) .empty) (.leaf 45494317440)) (.node 45627341760 (.leaf 45549744240) (.leaf 45808402640))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 46791304560 (.node 46500313860 (.node 46170524400 (.node 46110834000 (.leaf 46092926880) .empty) (.leaf 46351585280)) (.node 46544818320 (.leaf 46532646160) (.leaf 46713707040))) (.node 47045260080 (.node 46894767920 (.leaf 46833630480) (.leaf 47024097120)) (.node 47373285960 (.leaf 47256889680) (.leaf 47389914000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 45958152240 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 48498450000 (.node 47955267360 (.node 47667700080 (.node 47655962640 (.leaf 47606078520) .empty) (.leaf 47894006160)) (.node 48265657440 (.leaf 48032864880) (.leaf 48479050620))) (.node 49119230160 (.node 48886437600 (.leaf 48627779200) (.leaf 49034578320)) (.node 49201392240 (.leaf 49155044400) (.leaf 49246207920))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 50301100080 (.node 49728072240 (.node 49584815280 (.node 49551559200 (.leaf 49485047040) .empty) (.leaf 49618071360)) (.node 49817607840 (.leaf 49740010320) (.leaf 50283192960))) (.node 50903973120 (.node 50722912240 (.leaf 50360790480) (.leaf 50874127920)) (.node 51023896560 (.leaf 50981570640) (.leaf 51085034000))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 49352022720 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 47522938320 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 52084272240 (.node 51713204400 (.node 51563552040 (.node 51447155760 (.leaf 51235526160) .empty) (.leaf 51580180080)) (.node 51846228720 (.leaf 51796344600) (.leaf 51857966160))) (.node 52669316700 (.node 52223130960 (.leaf 52145533440) (.leaf 52455923520)) (.node 52818045280 (.leaf 52688716080) (.leaf 53224844400))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 53808337440 (.node 53608800960 (.node 53436474000 (.node 53391658320 (.leaf 53345310480) .empty) (.leaf 53542288800)) (.node 53741825280 (.leaf 53675313120) (.leaf 53775081360))) (.node 54020126160 (.node 53930276400 (.leaf 53918338320) (.leaf 54007873920)) (.node 54491366160 (.leaf 54473459040) (.leaf 54514540080))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 53309496240 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 55753818120 (.node 55275300080 (.node 55094239200 (.node 55064394000 (.leaf 54913178320) .empty) (.leaf 55171836720)) (.node 55425792240 (.leaf 55404629280) (.leaf 55637421840))) (.node 56048232240 (.node 55903470480 (.leaf 55770446160) (.leaf 55986610680)) (.node 56335799520 (.leaf 56258202000) (.leaf 56413397040))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 57799067040 (.node 57415110480 (.node 57034177200 (.node 56878982160 (.leaf 56859582780) .empty) (.leaf 57370433120)) (.node 57626740080 (.leaf 57499762320) (.leaf 57732554880))) (.node 58108604400 (.node 57932091360 (.leaf 57865579200) (.leaf 57965347440)) (.node 58663725120 (.leaf 58210392240) (.leaf 58681632240))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 56646189600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 54551056560 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 51214363200 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 59616058320 (.node 59284505280 (.node 59103444400 (.node 58838319540 (.leaf 58741322640) .empty) (.leaf 59254660080)) (.node 59465566160 (.leaf 59362102800) (.leaf 59594895360))) (.node 60093736560 (.node 59944084200 (.leaf 59827687920) (.leaf 59960712240)) (.node 60238498320 (.leaf 60146246160) (.leaf 60448468080))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 61817006160 (.node 61361380080 (.node 61049848860 (.node 60836455680 (.leaf 60603663120) .empty) (.leaf 61069248240)) (.node 61605376560 (.leaf 61560699200) (.leaf 61690028400))) (.node 62122357440 (.node 61989333120 (.leaf 61922820960) (.leaf 62055845280)) (.node 62298870480 (.leaf 62155613520) (.leaf 62853991200))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 60526065600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 63806324400 (.node 63444926160 (.node 63028585620 (.node 62931588720 (.leaf 62895072240) .empty) (.leaf 63293710480)) (.node 63655832240 (.leaf 63474771360) (.leaf 63785161440))) (.node 64017954000 (.node 63884929680 (.leaf 63836893120) (.leaf 63901557720)) (.node 64150978320 (.leaf 64134350280) (.leaf 64284002640))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 65750965280 (.node 65026721760 (.node 64638734160 (.node 64561136640 (.leaf 64380075760) .empty) (.leaf 64793929200)) (.node 65259514320 (.leaf 65181916800) (.leaf 65551646160))) (.node 66179599200 (.node 66007272240 (.leaf 65880294480) (.leaf 66113087040)) (.node 66246111360 (.leaf 66218901840) (.leaf 66272366160))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 64336512240 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 62871898320 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 67665037440 (.node 67218851700 (.node 67085338320 (.node 67062164400 (.leaf 67044257280) .empty) (.leaf 67121854800)) (.node 67483976560 (.leaf 67432244880) (.leaf 67635192240))) (.node 68027159200 (.node 67975427520 (.leaf 67846098320) (.leaf 67996590480)) (.node 68091823800 (.leaf 68075195760) (.leaf 68208220080))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 69372182880 (.node 68751402720 (.node 68570341840 (.node 68474268720 (.leaf 68341244400) .empty) (.leaf 68673805200)) (.node 68829000240 (.leaf 68781247920) (.leaf 68984195280))) (.node 70197538320 (.node 69741912240 (.leaf 69449780400) (.leaf 70070560560)) (.node 70303353120 (.leaf 70236840960) (.leaf 70369865280))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 68324616360 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 71674242640 (.node 71252430480 (.node 70536145680 (.node 70462632240 (.leaf 70436377440) .empty) (.leaf 71234523360)) (.node 71409117780 (.leaf 71312120880) (.leaf 71622510960))) (.node 72036364400 (.node 71825458320 (.leaf 71777706000) (.leaf 71855303520)) (.node 72186856560 (.leaf 72165693600) (.leaf 72217425280))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 73174461360 (.node 72760607920 (.node 72514882440 (.node 72398486160 (.leaf 72282089880) .empty) (.leaf 72531510480)) (.node 72971514000 (.leaf 72941668800) (.leaf 73019266320))) (.node 74260826640 (.node 73562448960 (.leaf 73387854540) (.leaf 73932178320)) (.node 74427107040 (.leaf 74387804400) (.leaf 74493619200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 72265461840 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 70409167920 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 66345879600 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 58704806160 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 44391750480 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 50 9 26797010240) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (50 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 68027159200 =
      [0, 3129766640, 4759314560, 9854885040, 12932920000, 20071891840, 21339318000, 32823750960, 33729055360, 41385344000, 41928526640, 43558074560, 45756670960, 45937731840, 46273987760, 46273987760, 73070998000, 75424789440, 88357709440, 98393655360, 100385325040] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 50 9 68027159200 = 26797010240 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 50 9 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 50 9 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 50 9 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 50 9 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 50 9 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 50 9 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 50 9 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 50 9 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 50 9 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 50 9 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 50 9 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 50 9 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 50 9 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 50 9 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 50 9 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 50 9 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 50 9 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 50 9 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 50 9 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 50 9 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 50 9 20 phases = true := by
  decide +kernel

theorem exactSample_50_9 :
    ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((26797010240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 50 9 (by decide) 26797010240 68027159200 phases ?_ phasesBound witnessGap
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
