import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1053692640 (.node 465585120 (.node 169303680 (.leaf 0) (.leaf 199536480)) (.node 573027840 (.leaf 550236960) (.leaf 698377680))) (.node 1230474960 (.node 1130706720 (.leaf 1086365280) (.leaf 1163962800)) (.node 1396755360 (.leaf 1241560320) (.leaf 1745944200))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2560718160 (.node 2061876960 (.node 1862340480 (.leaf 1804142340) (.leaf 2031644160)) (.node 2327925600 (.leaf 2256297120) (.leaf 2435368320))) (.node 3092815440 (.node 2993047200 (.leaf 2948705760) (.leaf 3026303280)) (.node 3192583680 (.leaf 3103900800) (.leaf 3259095840))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1775043270 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4811046240 (.node 3924217440 (.node 3666482820 (.leaf 3637383750) (.leaf 3893984640)) (.node 4190266080 (.leaf 4118637600) (.leaf 4297708800))) (.node 4966241280 (.node 4888643760 (.leaf 4855387680) (.leaf 4955155920)) (.node 5121436320 (.leaf 5054924160) (.leaf 5375391840))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6160049280 (.node 5756325120 (.node 5499724230 (.leaf 5470625160) (.leaf 5528823300)) (.node 5980978080 (.leaf 5897411520) (.leaf 6052606560))) (.node 6817496400 (.node 6717728160 (.leaf 6518191680) (.leaf 6750984240)) (.node 6917264640 (.leaf 6828581760) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5439994560 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3608284680 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7759752000 (.node 7362064710 (.node 7302335040 (.leaf 7237732320) (.leaf 7332965640)) (.node 7618665600 (.leaf 7391163780) (.leaf 7682154480))) (.node 8580068640 (.node 7914947040 (.leaf 7843318560) (.leaf 8380532160)) (.node 8679836880 (.leaf 8613324720) (.leaf 8690922240))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9710775360 (.node 9481006080 (.node 9100072800 (.leaf 8846117280) (.leaf 9195306120)) (.node 9622092480 (.leaf 9544494960) (.leaf 9705659040))) (.node 10475665200 (.node 10242872640 (.leaf 9777287520) (.leaf 10442409120)) (.node 10553262720 (.leaf 10542177360) (.leaf 10641945600))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8779605120 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11639628000 (.node 11388928320 (.node 11057646600 (.leaf 10962413280) (.leaf 11343346560)) (.node 11567999520 (.leaf 11406835440) (.leaf 11573115840))) (.node 12404517840 (.node 12105213120 (.leaf 11688636960) (.leaf 12338005680)) (.node 12493200720 (.leaf 12415603200) (.leaf 12504286080))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13550977440 (.node 13269175920 (.node 12919987080 (.leaf 12824753760) (.leaf 13251268800)) (.node 13435456320 (.leaf 13430340000) (.leaf 13501968480))) (.node 14355541200 (.node 14200346160 (.leaf 13967553600) (.leaf 14277943680)) (.node 14433138720 (.leaf 14366626560) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12570798240 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10708457760 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6983776800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15297796800 (.node 14898723840 (.node 14753228490 (.leaf 14724129420) (.leaf 14782327560)) (.node 15131516400 (.leaf 15113609280) (.leaf 15292680480))) (.node 16168501440 (.node 15829894080 (.leaf 15364308960) (.leaf 16140284160)) (.node 16228967040 (.leaf 16217881680) (.leaf 16295479200))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17226649440 (.node 16761064320 (.node 16615568970 (.leaf 16586469900) (.leaf 16644668040)) (.node 16993856880 (.leaf 16975949760) (.leaf 17160137280))) (.node 18030841920 (.node 17937279360 (.leaf 17692234560) (.leaf 18002624640)) (.node 18157819680 (.leaf 18091307520) (.leaf 18191075760))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16549434720 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19088989920 (.node 18623404800 (.node 18477909450 (.leaf 18448810380) (.leaf 18507008520)) (.node 18856197360 (.leaf 18838290240) (.leaf 19022477760))) (.node 19953648000 (.node 19799619840 (.leaf 19554575040) (.leaf 19893182400)) (.node 20053416240 (.leaf 20020160160) (.leaf 20153184480))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20884818240 (.node 20485745280 (.node 20340249930 (.leaf 20311150860) (.leaf 20369349000)) (.node 20700630720 (.leaf 20521559520) (.leaf 20718537840))) (.node 21815988480 (.node 21416915520 (.leaf 20951330400) (.leaf 21755522880)) (.node 21915756720 (.leaf 21882500640) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20274115680 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18411775200 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 22580878320 (.node 22231689480 (.node 22173491340 (.leaf 22136456160) (.leaf 22202590410)) (.node 22383900000 (.leaf 22348085760) (.leaf 22562971200))) (.node 23395652280 (.node 22930067160 (.leaf 22813670880) (.leaf 23279256000)) (.node 23678328960 (.leaf 23617863360) (.leaf 23744841120))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 24246240480 (.node 24035831820 (.node 23900036160 (.leaf 23877865440) (.leaf 23977633680)) (.node 24185921760 (.leaf 24094029960) (.leaf 24210426240))) (.node 25141596480 (.node 24443218800 (.leaf 24425311680) (.leaf 24676011360)) (.node 25480203840 (.leaf 25257992760) (.leaf 25540669440))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 23778097200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 26048262240 (.node 25762376640 (.node 25684779120 (.leaf 25640437680) (.leaf 25740205920)) (.node 25898172300 (.leaf 25839974160) (.leaf 25956370440))) (.node 26538351840 (.node 26108580960 (.leaf 26072766720) (.leaf 26305559280)) (.node 26961611040 (.leaf 26671376160) (.leaf 27003936960))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 27702314640 (.node 27502778160 (.node 27403009920 (.leaf 27342544320) (.leaf 27469522080)) (.node 27602546400 (.leaf 27547119600) (.leaf 27624717120))) (.node 28400692320 (.node 27935107200 (.leaf 27760512780) (.leaf 27970921440)) (.node 28823951520 (.leaf 28533716640) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 27120333240 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 25607181600 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 22015524960 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14687094240 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 29564655120 (.node 29365118640 (.node 29204884800 (.leaf 28982673720) (.leaf 29331862560)) (.node 29464886880 (.leaf 29409460080) (.leaf 29487057600))) (.node 29797447680 (.node 29622853260 (.leaf 29593754190) (.leaf 29654190720)) (.node 30263032800 (.leaf 29833261920) (.leaf 30396057120))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 31426995600 (.node 31067225280 (.node 30728617920 (.leaf 30686292000) (.leaf 30845014200)) (.node 31327227360 (.leaf 31194203040) (.leaf 31349398080))) (.node 31659788160 (.node 31485193740 (.leaf 31456094670) (.leaf 31516531200)) (.node 32125373280 (.leaf 31695602400) (.leaf 32258397600))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 30434564160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 33211738560 (.node 32707354680 (.node 32548632480 (.leaf 32296904640) (.leaf 32590958400)) (.node 33056543520 (.leaf 32929565760) (.leaf 33189567840))) (.node 33378871680 (.node 33318435150 (.leaf 33289336080) (.leaf 33347534220)) (.node 33557942880 (.leaf 33522128640) (.leaf 33987713760))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 35074079040 (.node 34569695160 (.node 34410972960 (.leaf 34142908800) (.leaf 34453298880)) (.node 34918884000 (.leaf 34802487720) (.leaf 35051908320))) (.node 35241212160 (.node 35180775630 (.leaf 35151676560) (.leaf 35209874700)) (.node 35850054240 (.leaf 35384469120) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 34120738080 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 32280568320 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 36936419520 (.node 36432035640 (.node 36273313440 (.leaf 36005249280) (.leaf 36315639360)) (.node 36781224480 (.leaf 36683206560) (.leaf 36914248800))) (.node 37091614560 (.node 37043116110 (.leaf 37014017040) (.leaf 37072215180)) (.node 37113785280 (.leaf 37103552640) (.leaf 37246809600))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 38776589280 (.node 38177979840 (.node 37845419040 (.leaf 37754720640) (.leaf 38135653920)) (.node 38545547040 (.leaf 38294376120) (.leaf 38643564960))) (.node 38953955040 (.node 38798760000 (.leaf 38786821920) (.leaf 38876357520)) (.node 38976125760 (.leaf 38965893120) (.leaf 39109150080))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 37712394720 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 40738698000 (.node 40505905440 (.node 39997994400 (.leaf 39617061120) (.leaf 40040320320)) (.node 40649162400 (.leaf 40638929760) (.leaf 40661100480))) (.node 81942981120 (.node 81564693210 (.leaf 81535594140) (.leaf 81593792280)) (.node 82175773680 (.leaf 82098176160) (.leaf 82209029760))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 82874151360 (.node 82641358800 (.node 82292169960 (.leaf 82286043840) (.leaf 82408566240)) (.node 82766708640 (.leaf 82757755080) (.leaf 82789499520))) (.node 83397934620 (.node 83170432800 (.leaf 83140200000) (.leaf 83339736480)) (.node 83805321600 (.leaf 83456132760) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 82253371200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 39574735200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 35983078560 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 84629049120 (.node 84270906720 (.node 84071370240 (.leaf 84038114160) (.leaf 84115711680)) (.node 84503699280 (.leaf 84449977920) (.leaf 84620095560))) (.node 85032773280 (.node 84736491840 (.leaf 84651840000) (.leaf 85002540480)) (.node 85202076960 (.leaf 85046881920) (.leaf 85260275100))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 86366039760 (.node 85978052160 (.node 85900454640 (.leaf 85667662080) (.leaf 85933710720)) (.node 86133247200 (.leaf 86033478960) (.leaf 86312318400))) (.node 86598832320 (.node 86491389600 (.leaf 86482436040) (.leaf 86514180480)) (.node 86864880960 (.leaf 86672345760) (.leaf 86895113760))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 85318473240 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 87995587680 (.node 87762795120 (.node 87122615580 (.leaf 87064417440) (.leaf 87530002560)) (.node 87840392640 (.leaf 87796051200) (.leaf 87895819440))) (.node 88353730080 (.node 88228380240 (.leaf 88174658880) (.leaf 88344776520)) (.node 88461172800 (.leaf 88376520960) (.leaf 88534686240))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 89702733120 (.node 88984956060 (.node 88926757920 (.leaf 88771562880) (.leaf 88955856990)) (.node 89625135600 (.leaf 89392343040) (.leaf 89658391680))) (.node 90090720720 (.node 89857928160 (.leaf 89758159920) (.leaf 90036999360)) (.node 90238861440 (.leaf 90207117000) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 88727221440 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 86909222400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 91620500400 (.node 91254683520 (.node 90818197470 (.leaf 90789098400) (.leaf 90847296540)) (.node 91520732160 (.leaf 91487476080) (.leaf 91565073600))) (.node 91953061200 (.node 91720268640 (.leaf 91642671120) (.leaf 91899339840)) (.node 92101201920 (.leaf 92069457480) (.leaf 92185853760))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 93482840880 (.node 93117024000 (.node 92709637020 (.leaf 92680537950) (.leaf 92920988160)) (.node 93383072640 (.leaf 93349816560) (.leaf 93427414080))) (.node 93815401680 (.node 93582609120 (.leaf 93505011600) (.leaf 93761680320)) (.node 93963542400 (.leaf 93931797960) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 92651438880 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 95289754560 (.node 94571977500 (.node 94513779360 (.leaf 94164590520) (.leaf 94542878430)) (.node 94979364480 (.leaf 94783328640) (.leaf 95245413120))) (.node 95624020800 (.node 95367352080 (.leaf 95345181360) (.leaf 95444949600)) (.node 95794138440 (.leaf 95677742160) (.leaf 95825882880))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 97486361280 (.node 96841704960 (.node 96405218910 (.leaf 96376119840) (.leaf 96434317980)) (.node 97207521840 (.leaf 97152095040) (.leaf 97307290080))) (.node 98238460320 (.node 97656478920 (.leaf 97540082640) (.leaf 97688223360)) (.node 100100800800 (.leaf 99169630560) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 95910534720 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 94048194240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 90323513280 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 83960516640 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 28866277440 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 51 4 26072766720) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (51 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 40738698000 =
      [0, 0, 10475665200, 10475665200, 25374389040, 25374389040, 32823750960, 32823750960, 33522128640, 33522128640, 59594895360, 59594895360, 77054337360, 77054337360, 78218300160, 78218300160, 89392343040, 89392343040, 93117024000, 106851785040, 106851785040] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 51 4 40738698000 = 26072766720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 51 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 51 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 51 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 51 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 51 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 51 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 51 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 51 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 51 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 51 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 51 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 51 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 51 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 51 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 51 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 51 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 51 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 51 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 51 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 51 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 51 4 20 phases = true := by
  decide +kernel

theorem exactSample_51_4 :
    ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((26072766720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 51 4 (by decide) 26072766720 40738698000 phases ?_ phasesBound witnessGap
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
