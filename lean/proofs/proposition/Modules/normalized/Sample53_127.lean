import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 750109360 (.node 336255920 (.node 232792560 (.node 63488880 (.leaf 33256080) .empty) (.leaf 299304720)) (.node 465585120 (.leaf 411863760) (.leaf 698377680))) (.node 1729316160 (.node 1396755360 (.node 1163962800 (.leaf 931170240) .empty) (.leaf 1629547920)) (.node 2137458960 (.leaf 1991669680) (.leaf 2232069840))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2715913200 (.node 2502520020 (.node 2473420950 (.node 2444321880 (.leaf 2405523120) .empty) (.leaf 2483120640)) (.node 2560718160 (.leaf 2536213680) (.leaf 2596532400))) (.node 3300176880 (.node 3026303280 (.leaf 2860022880) (.leaf 3222339120)) (.node 3425376240 (.leaf 3348631440) (.leaf 3491888400))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2294669520 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5034139110 (.node 4556082960 (.node 4290034320 (.node 4267863600 (.leaf 4211429040) .empty) (.leaf 4368283920)) (.node 4781201040 (.leaf 4629985360) (.leaf 5005040040))) (.node 5121436320 (.node 5063238180 (.leaf 5043838800) (.leaf 5082637560)) (.node 5354228880 (.leaf 5184925200) (.leaf 5420741040))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7258895280 (.node 6052606560 (.node 5587021440 (.node 5533300080 (.leaf 5457692240) .empty) (.leaf 5819814000)) (.node 6850752480 (.leaf 6285399120) (.leaf 7100173080))) (.node 7594857270 (.node 7416105840 (.leaf 7371764400) (.leaf 7565758200)) (.node 7623956340 (.leaf 7604556960) (.leaf 7643355720))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5436390960 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3802278480 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8923714800 (.node 8232391440 (.node 8096007920 (.node 7981459200 (.leaf 7717968720) .empty) (.leaf 8147739600)) (.node 8546812560 (.leaf 8470067760) (.leaf 8613324720))) (.node 9389299920 (.node 9332865360 (.node 9112165920 (.leaf 9029900880) .empty) (.leaf 9337568240)) (.node 9677519280 (.leaf 9489720240) (.leaf 9716026320))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10542177360 (.node 10204073880 (.node 10165275120 (.node 10126476360 (.leaf 9902637360) .empty) (.leaf 10184674500)) (.node 10306361520 (.leaf 10242872640) (.leaf 10475665200))) (.node 10708457760 (.node 10579128560 (.leaf 10557827280) (.leaf 10654736400)) (.node 11174042880 (.leaf 10941250320) (.leaf 11279857680))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9751421680 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12694041360 (.node 12380331600 (.node 11898286400 (.node 11672884080 (.leaf 11625934320) .empty) (.leaf 12087306000)) (.node 12537542160 (.leaf 12493200720) (.leaf 12687194520))) (.node 12774491730 (.node 12745392660 (.leaf 12725993280) (.leaf 12764792040)) (.node 12839405040 (.leaf 12803590800) (.leaf 13102895520))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14798955600 (.node 14045151120 (.node 13668248880 (.node 13353827760 (.leaf 13269175920) .empty) (.leaf 13734761040)) (.node 14271974640 (.leaf 14233602240) (.leaf 14459004560))) (.node 15247912680 (.node 15024073680 (.leaf 14872858000) (.leaf 15131516400)) (.node 15306110820 (.leaf 15286711440) (.leaf 15325510200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13217444240 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11406835440 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7682154480 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16062686640 (.node 15663613680 (.node 15523588080 (.node 15427797840 (.leaf 15364308960) .empty) (.leaf 15597101520)) (.node 15829894080 (.leaf 15700564880) (.leaf 15929662320))) (.node 16683466800 (.node 16401294000 (.node 16209713520 (.leaf 16192015840) .empty) (.leaf 16528271760)) (.node 16794320400 (.leaf 16747370640) (.leaf 17149051920))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17895928050 (.node 17815477680 (.node 17614637040 (.node 17511173680 (.leaf 17501767920) .empty) (.leaf 17658978480)) (.node 17866828980 (.leaf 17847429600) (.leaf 17886228360))) (.node 18390612240 (.node 17960841360 (.leaf 17925027120) (.leaf 18338880560)) (.node 18752734000 (.leaf 18475264080) (.leaf 18789685200))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17208742320 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20145510000 (.node 19448760240 (.node 19393410960 (.node 19355038560 (.leaf 19166587440) .empty) (.leaf 19438178760)) (.node 19951691760 (.leaf 19920391920) (.leaf 19994294320))) (.node 20446946520 (.node 20408147760 (.leaf 20252952720) (.leaf 20427547140)) (.node 20485745280 (.leaf 20456646210) (.leaf 20549234160))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 22017275280 (.node 21522730320 (.node 21184122960 (.node 21051098640 (.leaf 20951330400) .empty) (.leaf 21313452160)) (.node 21804903120 (.leaf 21578079600) (.leaf 21915756720))) (.node 22496226480 (.node 22270488240 (.leaf 22181805360) (.leaf 22330178640)) (.node 22703400720 (.leaf 22632610000) (.leaf 22968865920))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20718537840 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18883584720 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 23911121520 (.node 23512048560 (.node 23046463440 (.node 23017364370 (.leaf 23007664680) .empty) (.leaf 23460316880)) (.node 23762748240 (.leaf 23596700400) (.leaf 23822438640))) (.node 24514847280 (.node 24288023760 (.leaf 24005021040) (.leaf 24476474880)) (.node 24908803920 (.leaf 24570196560) (.leaf 25041828240))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 51330759480 (.node 25607181600 (.node 25548983460 (.node 25374389040 (.leaf 25141596480) .empty) (.leaf 25568382840)) (.node 51291960720 (.leaf 51272561340) (.leaf 51301660410))) (.node 52067935920 (.node 51705814160 (.leaf 51369558240) (.leaf 52045765200)) (.node 52235069040 (.leaf 52124370480) (.leaf 52378326000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 25073128080 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 53833279500 (.node 53035622640 (.node 52987168080 (.node 52910423280 (.leaf 52843911120) .empty) (.leaf 53024972000)) (.node 53176471920 (.leaf 53097866640) (.leaf 53619886320))) (.node 53930276400 (.node 53862378570 (.leaf 53852678880) (.leaf 53891477640)) (.node 54103729680 (.leaf 54041130000) (.leaf 54198340560))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 55737190080 (.node 55171836720 (.node 54706251600 (.node 54606483360 (.leaf 54485711280) .empty) (.leaf 54939044160)) (.node 55585690160 (.leaf 55404629280) (.leaf 55637421840))) (.node 56239943760 (.node 55999543600 (.leaf 55923935760) (.leaf 56145332880)) (.node 56393997660 (.leaf 56302543440) (.leaf 56413397040))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 54344129840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 52533521040 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 22988265300 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15335209890 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 57433250160 (.node 57167201520 (.node 56723787120 (.node 56510393940 (.leaf 56490994560) .empty) (.leaf 56827250480)) (.node 57318701440 (.leaf 57245806800) (.leaf 57356505360))) (.node 58108604400 (.node 57810152400 (.node 57654957360 (.leaf 57499762320) .empty) (.leaf 57965347440)) (.node 58275737520 (.leaf 58219302960) (.leaf 58297908240))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 59541174000 (.node 59051712720 (.node 59012913960 (.node 58974115200 (.leaf 58741322640) .empty) (.leaf 59042013030)) (.node 59162566320 (.leaf 59071112100) (.leaf 59465566160))) (.node 60060480480 (.node 59827687920 (.leaf 59727919680) (.leaf 59879419600)) (.node 60526065600 (.leaf 60293273040) (.leaf 60758858160))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 58637859280 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 61612430880 (.node 61423979760 (.node 61266769200 (.node 61120979920 (.leaf 60979398480) .empty) (.leaf 61361380080)) (.node 61573632120 (.leaf 61534833360) (.leaf 61602731190))) (.node 61845223440 (.node 61665523920 (.leaf 61631830260) (.leaf 61725842640)) (.node 62155613520 (.leaf 61989333120) (.leaf 62367243120))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 63419344560 (.node 62931588720 (.node 62554686480 (.node 62477941680 (.leaf 62440137760) .empty) (.leaf 62621198640)) (.node 63340739280 (.leaf 63086783760) (.leaf 63397173840))) (.node 64134350280 (.node 63759295600 (.leaf 63497594160) (.leaf 64095551520)) (.node 64173149040 (.leaf 64163449350) (.leaf 64192548420))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 62429487120 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 60858626400 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 65181916800 (.node 64587002480 (.node 64483539120 (.node 64314235440 (.leaf 64284002640) .empty) (.leaf 64550051280)) (.node 64716331680 (.leaf 64662610320) (.leaf 64949124240))) (.node 66545416080 (.node 66388205520 (.node 65980062720 (.leaf 65414709360) .empty) (.leaf 66501074640)) (.node 66724167510 (.leaf 66695068440) (.leaf 66733867200))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 67550923440 (.node 67110769440 (.node 66847278960 (.node 66811464720 (.leaf 66772665960) .empty) (.leaf 66966659760)) (.node 67361701680 (.leaf 67277049840) (.leaf 67473085680))) (.node 68053025040 (.node 67676122800 (.leaf 67599378000) (.leaf 67742634960)) (.node 68462175600 (.leaf 68159211120) (.leaf 68518610160))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 66753266580 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 69313984740 (.node 69031947600 (.node 68806829520 (.node 68790201480 (.leaf 68619030480) .empty) (.leaf 68880731920)) (.node 69284885670 (.leaf 69255786600) (.leaf 69294585360))) (.node 69604975440 (.node 69372182880 (.leaf 69333384120) (.leaf 69435671760)) (.node 69687137520 (.leaf 69671487600) (.leaf 69708438800))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 71509641840 (.node 70755244560 (.node 70303353120 (.node 70070560560 (.leaf 69837768000) .empty) (.leaf 70536145680)) (.node 71027596640 (.leaf 70802194320) (.leaf 71216616240))) (.node 71855303520 (.node 71666852400 (.leaf 71622510960) (.leaf 71816504760)) (.node 71894102280 (.leaf 71874702900) (.leaf 71932901040))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 69784046640 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 68540780880 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 64250746560 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 73583611920 (.node 72797559120 (.node 72398486160 (.node 72346754480 (.leaf 72232205760) .empty) (.leaf 72483138000)) (.node 73174461360 (.leaf 72864071280) (.leaf 73362912480))) (.node 74153383920 (.node 73966772880 (.node 73928265840 (.leaf 73588314800) .empty) (.leaf 74002168240)) (.node 74377222920 (.leaf 74260826640) (.leaf 74416021680))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 74829875120 (.node 74652898320 (.node 74493619200 (.node 74464520130 (.leaf 74454820440) .empty) (.leaf 74557108080)) (.node 74792923920 (.leaf 74726411760) (.leaf 74808573840))) (.node 75191996880 (.node 74959204320 (.leaf 74905482960) (.leaf 75058972560)) (.node 75530604240 (.leaf 75424789440) (.leaf 75657582000))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 74435421060 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 76937941080 (.node 76631078160 (.node 76149032960 (.node 75923630640 (.leaf 75876680880) .empty) (.leaf 76338052560)) (.node 76743947280 (.leaf 76640483920) (.leaf 76788288720))) (.node 77015538600 (.node 76976739840 (.leaf 76944787920) (.leaf 76996139220)) (.node 77054337360 (.leaf 77025238290) (.leaf 77090151600))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 78522721200 (.node 77918995440 (.node 77604574320 (.node 77519922480 (.leaf 77468190800) .empty) (.leaf 77882044240)) (.node 78295897680 (.leaf 78012894960) (.leaf 78484348800))) (.node 79274820240 (.node 79049702160 (.leaf 78578070480) (.leaf 79123604560)) (.node 79537458000 (.leaf 79382262960) (.leaf 79556857380))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 77353642080 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 75812777040 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 80460460080 (.node 80080640640 (.node 79678544400 (.node 79615055520 (.leaf 79585956450) .empty) (.leaf 79847848080)) (.node 80313433200 (.leaf 80180408880) (.leaf 80442762400))) (.node 80934213360 (.node 80707389840 (.leaf 80652040560) (.leaf 80779018320)) (.node 81128207160 (.leaf 81045066960) (.leaf 81146585520))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 82175773680 (.node 82098176160 (.node 81909725040 (.node 81761920240 (.leaf 81459488880) .empty) (.leaf 82066224240)) (.node 82136974920 (.leaf 82117575540) (.leaf 82146674610))) (.node 82951748880 (.node 82641358800 (.leaf 82589627120) (.leaf 82726010640)) (.node 83040431760 (.leaf 83003480560) (.leaf 83134331280))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 81399798480 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 84658894320 (.node 84202438320 (.node 83699506800 (.node 83644157520 (.leaf 83605785120) .empty) (.leaf 84171138480)) (.node 84396256560 (.leaf 84245040880) (.leaf 84503699280))) (.node 84736491840 (.node 84697693080 (.leaf 84678293700) (.leaf 84707392770)) (.node 84969284400 (.leaf 84799980720) (.leaf 85202076960))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 86580925200 (.node 86055649680 (.node 85773476880 (.node 85434869520 (.leaf 85301845200) .empty) (.leaf 85828826160)) (.node 86432551920 (.leaf 86166503280) (.leaf 86521234800))) (.node 86954147280 (.node 86831624880 (.leaf 86746973040) (.leaf 86883356560)) (.node 87258411240 (.leaf 87239011860) (.leaf 87297210000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 85270545360 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 83417334000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 79576256760 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 71968715280 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 56452195800 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 53 127 30048147360) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (127 * (maximumGapScale / 10) : ℕ) 7717968720 =
      [0, 3402352800, 18086191200, 19518760800, 20199231360, 29152791360, 37963094400, 39180778560, 50856220800, 80904368160, 80904368160, 84593234880, 85202076960, 85954176000, 86097432960, 91756082880, 101246856480, 111024144000, 112993927200, 113065555680, 123165171360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 127 7717968720 = 30048147360 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 53 127 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 53 127 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 53 127 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 53 127 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 53 127 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 53 127 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 53 127 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 53 127 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 53 127 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 53 127 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 53 127 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 53 127 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 53 127 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 53 127 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 53 127 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 53 127 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 53 127 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 53 127 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 53 127 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 53 127 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 53 127 20 phases = true := by
  decide +kernel

theorem exactSample_53_127 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((127 : ℕ) : ℝ)/10) =
      ((30048147360 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 53 127 (by decide) 30048147360 7717968720 phases ?_ phasesBound witnessGap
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
