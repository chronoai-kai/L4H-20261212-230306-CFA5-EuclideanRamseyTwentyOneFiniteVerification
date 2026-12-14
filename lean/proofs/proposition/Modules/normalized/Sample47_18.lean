import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1030938480 (.node 798145920 (.node 465585120 (.node 164324160 (.leaf 51731680) .empty) (.leaf 620780160)) (.node 931170240 (.leaf 879438560) (.leaf 1004683680))) (.node 1396755360 (.node 1293292000 (.node 1202761560 (.leaf 1163962800) .empty) (.leaf 1338557220)) (.node 1596291840 (.leaf 1523733120) (.leaf 1707145440))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2677114440 (.node 2161645200 (.node 2007835830 (.node 1939938000 (.leaf 1928852640) .empty) (.leaf 2108826720)) (.node 2394437760 (.leaf 2211529320) (.leaf 2534852320))) (.node 3026303280 (.node 2793510720 (.leaf 2726998560) (.leaf 2948705760)) (.node 3292351920 (.leaf 3089792160) (.leaf 3414290880))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4423058640 (.node 3828144320 (.node 3640029120 (.node 3595351760 (.leaf 3550086540) .empty) (.leaf 3724680960)) (.node 4053329280 (.leaf 3857705280) (.leaf 4141257120))) (.node 4548408480 (.node 4476780000 (.leaf 4440965760) (.leaf 4512594240)) (.node 4620036960 (.leaf 4584222720) (.leaf 4655851200))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5761615860 (.node 5206088160 (.node 5092337250 (.node 5069704640 (.leaf 4888643760) .empty) (.leaf 5160235080)) (.node 5587021440 (.leaf 5483558080) (.leaf 5742216480))) (.node 6052606560 (.node 5897411520 (.leaf 5786557920) (.leaf 5997831840)) (.node 6285399120 (.leaf 6221910240) (.leaf 6311264960))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4691665440 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3525144480 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7371764400 (.node 6828581760 (.node 6763236480 (.node 6634587960 (.leaf 6600353760) .empty) (.leaf 6772147200)) (.node 6983776800 (.leaf 6917264640) (.leaf 7138971840))) (.node 8047971360 (.node 7787969280 (.node 7604556960 (.leaf 7507560060) .empty) (.leaf 7914947040)) (.node 8176838670 (.leaf 8108940840) (.leaf 8280763920))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9544494960 (.node 9178678080 (.node 8846117280 (.node 8544856320 (.leaf 8432263840) .empty) (.leaf 9001312320)) (.node 9259970720 (.leaf 9195306120) (.leaf 9411470640))) (.node 9777287520 (.node 9673824160 (.leaf 9583293720) (.leaf 9719089380)) (.node 9904265280 (.leaf 9899809920) (.leaf 9976824000))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8338206240 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11107530720 (.node 10592061480 (.node 10489358880 (.node 10388367990 (.leaf 10320470160) .empty) (.leaf 10542177360)) (.node 10915384480 (.leaf 10774969920) (.leaf 11057646600))) (.node 11406835440 (.node 11174042880 (.leaf 11148177040) (.leaf 11329237920)) (.node 11672884080 (.leaf 11470324320) (.leaf 11794823040))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12893126400 (.node 12433861440 (.node 12105213120 (.node 11950018080 (.leaf 11930618700) .empty) (.leaf 12208676480)) (.node 12803590800 (.leaf 12521789280) (.leaf 12857312160))) (.node 13036383360 (.node 12964754880 (.leaf 12928940640) (.leaf 13000569120)) (.node 13108011840 (.leaf 13072197600) (.leaf 13269175920))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11905676640 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10087677600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6518191680 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14277943680 (.node 13967553600 (.node 13586620320 (.node 13540767240 (.leaf 13472869410) .empty) (.leaf 13864090240)) (.node 14142148020 (.leaf 14122748640) (.leaf 14167090080))) (.node 14898723840 (.node 14665931280 (.node 14602442400 (.leaf 14433138720) .empty) (.leaf 14691797120)) (.node 15015120120 (.leaf 14980885920) (.leaf 15152679360))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 16168501440 (.node 15684398730 (.node 15519504000 (.node 15364308960 (.leaf 15297796800) .empty) (.leaf 15658362720)) (.node 15985089120 (.leaf 15752296560) (.leaf 16095942720))) (.node 16489473000 (.node 16353677340 (.leaf 16295479200) (.leaf 16428503520)) (.node 16661296080 (.leaf 16528271760) (.leaf 16718738400))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 15209113920 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 17963825880 (.node 17640502880 (.node 17381844480 (.node 17226649440 (.leaf 16925388480) .empty) (.leaf 17559210240)) (.node 17792002800 (.leaf 17734560480) (.leaf 17925027120))) (.node 18280342080 (.node 18099621540 (.leaf 18024795360) (.leaf 18157819680)) (.node 18357356160 (.leaf 18284797440) (.leaf 18468209760))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 19528709200 (.node 19244184960 (.node 18922709520 (.node 18869891040 (.leaf 18768900150) .empty) (.leaf 19155502080)) (.node 19472412960 (.leaf 19438178760) (.leaf 19488062880))) (.node 20136556440 (.node 19787367600 (.leaf 19554575040) (.leaf 19850856480)) (.node 20286208800 (.leaf 20175355200) (.leaf 20311150860))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 18701002320 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 16812796000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 21452729760 (.node 21309472800 (.node 21184122960 (.node 20589208640 (.leaf 20485745280) .empty) (.leaf 21273658560)) (.node 21381101280 (.leaf 21345287040) (.leaf 21416915520))) (.node 21830768960 (.node 21524358240 (.leaf 21488544000) (.leaf 21649708080)) (.node 22244622400 (.leaf 21853401570) (.leaf 22348085760))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 23305121840 (.node 22982974560 (.node 22658475840 (.node 22547622240 (.leaf 22522680180) .empty) (.leaf 22813670880)) (.node 23072329280 (.leaf 23046463440) (.leaf 23279256000))) (.node 23589646080 (.node 23395652280 (.leaf 23361418080) (.leaf 23533211520)) (.node 23744841120 (.leaf 23678328960) (.leaf 23900036160))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 22503280800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 24809035680 (.node 24476474880 (.node 24132828720 (.node 24064930890 (.leaf 24038894880) .empty) (.leaf 24365621280)) (.node 24676011360 (.leaf 24549033600) (.leaf 24734209500))) (.node 25099270560 (.node 24908803920 (.leaf 24870005160) (.leaf 25041828240)) (.node 25305920640 (.leaf 25193328160) (.leaf 25607181600))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 52455923520 (.node 51679948320 (.node 51546924000 (.node 51485954520 (.leaf 51418056690) .empty) (.leaf 51652560960)) (.node 52087335300 (.leaf 51990338400) (.leaf 52223130960))) (.node 52822748160 (.node 52677630720 (.leaf 52611118560) (.leaf 52766313600)) (.node 52960307400 (.leaf 52831658880) (.leaf 53283630400))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 51256689120 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 23911121520 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 20330550240 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13450236800 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 54388807200 (.node 53808337440 (.node 53597063520 (.node 53542288800 (.leaf 53372985120) .empty) (.leaf 53697483840)) (.node 53852678880 (.leaf 53833279500) (.leaf 54111337280))) (.node 55010672640 (.node 54939044160 (.node 54502558110 (.leaf 54434660280) .empty) (.leaf 54974858400)) (.node 55082301120 (.leaf 55046486880) (.leaf 55118115360))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 55954866240 (.node 55715019360 (.node 55404629280 (.node 55189743840 (.leaf 55171836720) .empty) (.leaf 55541566080)) (.node 55870214400 (.leaf 55737190080) (.leaf 55909013160))) (.node 56069750880 (.node 55999543600 (.leaf 55968232320) (.leaf 56044808820)) (.node 56505103200 (.leaf 56302543440) (.leaf 56568592080))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 55153929600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 57520925280 (.node 57060043040 (.node 56867896800 (.node 56801384640 (.leaf 56714087430) .empty) (.leaf 56917780920)) (.node 57433250160 (.leaf 57383366040) (.leaf 57486068640))) (.node 57887749920 (.node 57666042720 (.leaf 57654957360) (.leaf 57732554880)) (.node 58071162240 (.leaf 57998603520) (.leaf 58088590560))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 58796749440 (.node 58563956880 (.node 58301603360 (.node 58256338140 (.leaf 58198140000) .empty) (.leaf 58430932560)) (.node 58663725120 (.leaf 58590211680) (.leaf 58715456800))) (.node 59594895360 (.node 59129310240 (.leaf 58974115200) (.leaf 59543163680)) (.node 59775956240 (.leaf 59637221280) (.leaf 59798588850))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 58120542480 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 56646189600 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 60991650720 (.node 60370870560 (.node 60060480480 (.node 60033093120 (.leaf 59927456160) .empty) (.leaf 60293273040)) (.node 60603663120 (.leaf 60467867460) (.leaf 60836455680))) (.node 61664162560 (.node 61203280320 (.node 61146845760 (.leaf 61058162880) .empty) (.leaf 61340839560)) (.node 61726785120 (.leaf 61690028400) (.leaf 61922820960))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 63009186240 (.node 62769339360 (.node 62213811660 (.node 62188869600 (.leaf 62078016000) .empty) (.leaf 62491869440)) (.node 62883090270 (.leaf 62815192440) (.leaf 62987015520))) (.node 63427019040 (.node 63355390560 (.leaf 63319576320) (.leaf 63391204800)) (.node 63498647520 (.leaf 63462833280) (.leaf 63534461760))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 61977595680 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 64289545320 (.node 63922098240 (.node 63785161440 (.node 63606090240 (.leaf 63570276000) .empty) (.leaf 63901557720)) (.node 64117722240 (.leaf 64095551520) (.leaf 64250746560))) (.node 64425340980 (.node 64348764480 (.leaf 64335398400) (.leaf 64380075760)) (.node 64524620160 (.leaf 64450283040) (.leaf 64612868320))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 65763898200 (.node 65181916800 (.node 65026721760 (.node 64915868160 (.leaf 64885635360) .empty) (.leaf 65094619590)) (.node 65298313080 (.leaf 65248428960) (.leaf 65440575200))) (.node 66035489520 (.node 65854428640 (.leaf 65813782320) (.leaf 65901457440)) (.node 66113087040 (.leaf 66046574880) (.leaf 66268282080))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 64683075600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 63552368880 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 59866486680 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 67177281600 (.node 66636870300 (.node 66501074640 (.node 66469122720 (.leaf 66451694400) .empty) (.leaf 66578672160)) (.node 67044257280 (.leaf 66811464720) (.leaf 67095988960))) (.node 67975427520 (.node 67485337920 (.node 67467516480 (.leaf 67354647360) .empty) (.leaf 67509842400)) (.node 68156488400 (.leaf 68017753440) (.leaf 68179121010))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 69438695040 (.node 68848399620 (.node 68441012640 (.node 68413625280 (.leaf 68307988320) .empty) (.leaf 68673805200)) (.node 69216987840 (.leaf 68984195280) (.leaf 69372182880))) (.node 70070560560 (.node 69721371720 (.leaf 69583812480) (.leaf 70044694720)) (.node 70303353120 (.leaf 70107317280) (.leaf 70358127840))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 68247018840 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 71234523360 (.node 70960649760 (.node 70802194320 (.node 70569401760 (.leaf 70458548160) .empty) (.leaf 70872401600)) (.node 71149871520 (.leaf 71059928940) (.leaf 71195724600))) (.node 71771736960 (.node 71389718400 (.leaf 71367547680) (.leaf 71700108480)) (.node 71843365440 (.leaf 71807551200) (.leaf 71879179680))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 72670077480 (.node 72165693600 (.node 71986622400 (.node 71950808160 (.leaf 71932901040) .empty) (.leaf 72022436640)) (.node 72498254400 (.leaf 72476083680) (.leaf 72631278720))) (.node 72993400480 (.node 72805873140 (.leaf 72715930560) (.leaf 72905152320)) (.node 73243890720 (.leaf 73063607760) (.leaf 73266167520))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 71914993920 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 70390650330 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 74281989600 (.node 73821107360 (.node 73562448960 (.node 73475151750 (.leaf 73407253920) .empty) (.leaf 73628961120)) (.node 74194314480 (.leaf 74144430360) (.leaf 74234960800))) (.node 74832226560 (.node 74493619200 (.leaf 74427107040) (.leaf 74648814240)) (.node 74849654880 (.leaf 74842808040) (.leaf 74881606800))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 76355959680 (.node 75735179520 (.node 75476521120 (.node 75424789440 (.leaf 75191996880) .empty) (.leaf 75557813760)) (.node 75865870080 (.leaf 75848048640) (.leaf 75890374560))) (.node 76688520480 (.node 76537020560 (.leaf 76398285600) (.leaf 76559653170)) (.node 76794157440 (.leaf 76769813120) (.leaf 76821544800))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 75017402460 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 78011373440 (.node 77597520000 (.node 77396679360 (.node 77364727440 (.leaf 77228931780) .empty) (.leaf 77414107680)) (.node 77819227200 (.leaf 77752715040) (.leaf 77964344640))) (.node 78617373120 (.node 78425226880 (.leaf 78101903880) (.leaf 78451092720)) (.node 78771182490 (.leaf 78683885280) (.leaf 78839080320))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 79748079840 (.node 79440461100 (.node 79252933760 (.node 79182726480 (.leaf 79002443520) .empty) (.leaf 79341181920)) (.node 79576256760 (.leaf 79530403680) (.leaf 79615055520))) (.node 80223897600 (.node 80080640640 (.leaf 79770250560) (.leaf 80188083360)) (.node 80295526080 (.leaf 80259711840) (.leaf 80313433200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 78949933920 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 77054337360 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 73296400320 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 66379135680 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 53309496240 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 47 18 25607181600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (18 * (maximumGapScale / 10) : ℕ) 13036383360 =
      [0, 6052606560, 6052606560, 31659788160, 31659788160, 32590958400, 32590958400, 48886437600, 48886437600, 65181916800, 65181916800, 66578672160, 90323513280, 90323513280, 92185853760, 99169630560, 99169630560, 99635215680, 99635215680, 107084577600, 107084577600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 18 13036383360 = 25607181600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 47 18 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 47 18 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 47 18 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 47 18 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 47 18 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 47 18 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 47 18 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 47 18 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 47 18 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 47 18 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 47 18 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 47 18 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 47 18 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 47 18 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 47 18 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 47 18 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 47 18 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 47 18 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 47 18 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 47 18 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 47 18 20 phases = true := by
  decide +kernel

theorem exactSample_47_18 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((18 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 47 18 (by decide) 25607181600 13036383360 phases ?_ phasesBound witnessGap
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
