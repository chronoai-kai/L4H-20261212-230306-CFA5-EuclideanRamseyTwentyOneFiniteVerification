import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 359770320 (.node 232792560 (.node 133024320 (.node 95855760 (.leaf 63488880) .empty) (.leaf 174594420)) (.node 261891630 (.leaf 260179920) (.leaf 349188840))) (.node 588828240 (.node 498841200 (.node 447678000 (.leaf 424504080) .empty) (.leaf 504383880)) (.node 853572720 (.leaf 698377680) (.leaf 864658080))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1396755360 (.node 1251260010 (.node 1199777040 (.node 1163962800 (.leaf 1060499440) .empty) (.leaf 1230474960)) (.node 1338557220 (.leaf 1319157840) (.leaf 1375592400))) (.node 1671873840 (.node 1629547920 (.leaf 1596291840) (.leaf 1668346680)) (.node 1784742960 (.leaf 1678556880) (.leaf 1862340480))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1008767760 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4836912080 (.node 2327925600 (.node 2250328080 (.node 2095133040 (.leaf 1962108720) .empty) (.leaf 2302059760)) (.node 4785180400 (.leaf 4733448720) (.leaf 4811046240))) (.node 5231706480 (.node 4955155920 (.leaf 4888643760) (.leaf 4960272240)) (.node 5470625160 (.leaf 5354228880) (.leaf 5620277520))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6285399120 (.node 5975009040 (.node 5819814000 (.node 5703417720 (.leaf 5686789680) .empty) (.leaf 5904465840)) (.node 6130204080 (.leaf 6078472400) (.leaf 6200747280))) (.node 6459993540 (.node 6392841840 (.leaf 6351911280) (.leaf 6418423440)) (.node 6530443920 (.leaf 6497028720) (.leaf 6547290750))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5640742800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1951876080 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7345898560 (.node 7216569360 (.node 7144940880 (.node 7083545040 (.leaf 6750984240) .empty) (.leaf 7150057200)) (.node 7294166880 (.leaf 7268301040) (.leaf 7320032720))) (.node 7512850800 (.node 7423496080 (.leaf 7371764400) (.leaf 7449361920)) (.node 7809132240 (.leaf 7623956340) (.leaf 7837349520))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8366838480 (.node 8038190160 (.node 7948203120 (.node 7914947040 (.leaf 7897039920) .empty) (.leaf 7953745800)) (.node 8202514320 (.leaf 8147739600) (.leaf 8302934640))) (.node 8561593040 (.node 8458129680 (.leaf 8380532160) (.leaf 8531162640)) (.node 8649138960 (.leaf 8613324720) (.leaf 8679836880))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7881690960 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9401238000 (.node 9121235760 (.node 8846117280 (.node 8787919140 (.leaf 8784856080) .empty) (.leaf 9078909840)) (.node 9311702400 (.leaf 9272903640) (.leaf 9344958480))) (.node 9602693100 (.node 9417517200 (.leaf 9411470640) (.leaf 9544494960)) (.node 9699690000 (.leaf 9689990310) (.leaf 9751421680))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10143104400 (.node 9932482560 (.node 9854885040 (.node 9829019200 (.leaf 9803153360) .empty) (.leaf 9906616720)) (.node 10081708560 (.leaf 10010080080) (.leaf 10083593520))) (.node 10433339280 (.node 10242872640 (.leaf 10153337040) (.leaf 10320470160)) (.node 10508921280 (.leaf 10436866440) (.leaf 10592061480))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9777287520 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8700621930 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6634587960 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11406835440 (.node 10941250320 (.node 10833807600 (.node 10786055280 (.leaf 10766655900) .empty) (.leaf 10874738160)) (.node 11096445360 (.leaf 11025902160) (.leaf 11240555040))) (.node 11843321490 (.node 11606371920 (.leaf 11585906640) (.leaf 11756024280)) (.node 11930618700 (.leaf 11872420560) (.leaf 11972188800))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 12389737360 (.node 12260408160 (.node 12182810640 (.node 12173681520 (.leaf 12041724240) .empty) (.leaf 12234542320)) (.node 12312139840 (.leaf 12286274000) (.leaf 12338005680))) (.node 12634287120 (.node 12454401960 (.leaf 12415603200) (.leaf 12502329840)) (.node 12745392660 (.leaf 12703822560) (.leaf 12803590800))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 12009357360 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 13734761040 (.node 13435456320 (.node 13090104720 (.node 13069639440 (.leaf 12919987080) .empty) (.leaf 13269175920)) (.node 13636743120 (.leaf 13579566000) (.leaf 13650109200))) (.node 13946390640 (.node 13842203760 (.leaf 13801273200) (.leaf 13909355460)) (.node 14167090080 (.leaf 14083949880) (.leaf 14200346160))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 14846992160 (.node 14665931280 (.node 14594302800 (.node 14532906960 (.leaf 14355541200) .empty) (.leaf 14599419120)) (.node 14769394640 (.leaf 14743528800) (.leaf 14821126320))) (.node 14976321360 (.node 14898723840 (.leaf 14872858000) (.leaf 14924589680)) (.node 15073318260 (.leaf 14986021050) (.leaf 15131516400))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 14239144920 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 12832689870 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 15597101520 (.node 15346401840 (.node 15286711440 (.node 15274773360 (.leaf 15264540720) .empty) (.leaf 15331052880)) (.node 15403107720 (.leaf 15364308960) (.leaf 15554775600))) (.node 15996174480 (.node 15891155280 (.leaf 15829894080) (.leaf 15980524560)) (.node 16062686640 (.leaf 16026872400) (.leaf 16144848720))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 16778971440 (.node 16570597680 (.node 16473497040 (.node 16373076720 (.leaf 16309172880) .empty) (.leaf 16528271760)) (.node 16727808240 (.leaf 16722265560) (.leaf 16761064320))) (.node 16866879120 (.node 16838661840 (.leaf 16794320400) (.leaf 16860832560)) (.node 17052055020 (.leaf 16993856880) (.leaf 17139352230))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 16295479200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 17459442000 (.node 17330112800 (.node 17252515280 (.node 17226649440 (.leaf 17189892720) .empty) (.leaf 17304246960)) (.node 17381844480 (.leaf 17355978640) (.leaf 17407710320))) (.node 17886228360 (.node 17531070480 (.leaf 17525954160) (.leaf 17592466320)) (.node 18041423400 (.leaf 17925027120) (.leaf 18128720610))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 18701002320 (.node 18390612240 (.node 18283169520 (.node 18257587920 (.leaf 18216017820) .empty) (.leaf 18324100080)) (.node 18545807280 (.leaf 18475264080) (.leaf 18597538960))) (.node 19035268560 (.node 18856197360 (.leaf 18771545520) (.leaf 18989221680)) (.node 19205386200 (.leaf 19055733840) (.leaf 19321782480))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 18178982640 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 17163160560 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 15258494160 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10729620720 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 19942562640 (.node 19813233440 (.node 19735635920 (.node 19709770080 (.leaf 19444304880) .empty) (.leaf 19787367600)) (.node 19864965120 (.leaf 19839099280) (.leaf 19890830960))) (.node 20194754580 (.node 20116015920 (.node 20083649040 (.leaf 19951691760) .empty) (.leaf 20153184480)) (.node 20280340080 (.leaf 20252952720) (.leaf 20282051790))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 20884818240 (.node 20539466640 (.node 20519001360 (.node 20467838160 (.leaf 20444664240) .empty) (.leaf 20524544040)) (.node 20743042320 (.leaf 20718537840) (.leaf 20873732880))) (.node 21219937200 (.node 21080659600 (.leaf 21028927920) (.leaf 21184122960)) (.node 21271420170 (.leaf 21250635120) (.leaf 21339318000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 20369349000 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 21972036240 (.node 21688506840 (.node 21616452000 (.node 21416915520 (.leaf 21395752560) .empty) (.leaf 21649708080)) (.node 21804903120 (.leaf 21692034000) (.leaf 21882500640))) (.node 22322219920 (.node 22115293200 (.leaf 21982268880) (.leaf 22270488240)) (.node 22373951600 (.leaf 22348085760) (.leaf 22425683280))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 23079719520 (.node 22997454480 (.node 22724135280 (.node 22713902640 (.leaf 22707856080) .empty) (.leaf 22813670880)) (.node 23007664680 (.leaf 23004137520) (.leaf 23046463440))) (.node 23356853520 (.node 23300418960 (.leaf 23279256000) (.leaf 23337454140)) (.node 23445536400 (.leaf 23424751350) (.leaf 23476234320))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 22580878320 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 21358717380 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 24177170160 (.node 23822438640 (.node 23744841120 (.node 23667243600 (.leaf 23563780240) .empty) (.leaf 23811353280)) (.node 24087183120 (.leaf 23922858960) (.leaf 24171627480))) (.node 24288023760 (.node 24243682320 (.leaf 24228333360) (.leaf 24251507280)) (.node 24316241040 (.leaf 24296191920) (.leaf 24326822520))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 24908803920 (.node 24753608880 (.node 24612522480 (.node 24501416940 (.leaf 24443218800) .empty) (.leaf 24676011360)) (.node 24831206400 (.leaf 24805340560) (.leaf 24857072240))) (.node 25490785320 (.node 24980432400 (.leaf 24975316080) (.leaf 25374389040)) (.node 25640437680 (.leaf 25578082530) (.leaf 25660902960))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 24415831440 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 26220907440 (.node 25956370440 (.node 25839974160 (.node 25732531440 (.leaf 25706949840) .empty) (.leaf 25924626000)) (.node 26098632560 (.leaf 25995169200) (.leaf 26150364240))) (.node 26438583600 (.node 26372071440 (.leaf 26305559280) (.leaf 26413002000)) (.node 26505095760 (.leaf 26480153700) (.leaf 26550604080))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 27391924560 (.node 27236729520 (.node 27165101040 (.node 26771144400 (.leaf 26654748120) .empty) (.leaf 27170217360)) (.node 27314327040 (.leaf 27288461200) (.leaf 27340192880))) (.node 27702314640 (.node 27533010960 (.leaf 27469522080) (.leaf 27644116500)) (.node 27829292400 (.leaf 27818710920) (.leaf 27849341520))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 26567450910 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 25665379740 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 23512048560 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 28323094800 (.node 27973905960 (.node 27917200080 (.node 27901851120 (.leaf 27894026160) .empty) (.leaf 27968363280)) (.node 28167899760 (.leaf 28058350320) (.leaf 28222674480))) (.node 28581753200 (.node 28400692320 (.leaf 28386998640) (.leaf 28478289840)) (.node 28669299120 (.leaf 28633484880) (.leaf 28699997040))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 29331862560 (.node 29065813920 (.node 28845114480 (.node 28808079300 (.leaf 28788679920) .empty) (.leaf 28866277440)) (.node 29137868760 (.leaf 29099070000) (.leaf 29141395920))) (.node 29564655120 (.node 29431630800 (.leaf 29421398160) (.leaf 29437677360)) (.node 29710150470 (.leaf 29622853260) (.leaf 29719850160))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 28720782090 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 30163264560 (.node 29926776880 (.node 29849179360 (.node 29823313520 (.leaf 29797447680) .empty) (.leaf 29875045200)) (.node 30030240240 (.leaf 29952642720) (.leaf 30103753680))) (.node 30453499440 (.node 30263032800 (.leaf 30173497200) (.leaf 30340630320)) (.node 30495825360 (.leaf 30457026600) (.leaf 30529081440))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 31116605520 (.node 30925596240 (.node 30853967760 (.node 30806215440 (.leaf 30786816060) .empty) (.leaf 30894898320)) (.node 31046062320 (.leaf 30961410480) (.leaf 31064873840))) (.node 31606066800 (.node 31402491120 (.leaf 31260715200) (.leaf 31426995600)) (.node 31776184440 (.leaf 31626532080) (.leaf 31863481650))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 30749780880 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 29771581840 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 32280568320 (.node 32061884400 (.node 31992348960 (.node 31950778860 (.leaf 31892580720) .empty) (.leaf 32029517520)) (.node 32202970800 (.leaf 32193841680) (.leaf 32254702480))) (.node 32409897520 (.node 32332300000 (.leaf 32306434160) (.leaf 32358165840)) (.node 32707354680 (.leaf 32435763360) (.leaf 32723982720))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 33754921200 (.node 33455616480 (.node 33110264880 (.node 33089799600 (.leaf 32940147240) .empty) (.leaf 33289336080)) (.node 33656903280 (.leaf 33599726160) (.leaf 33670269360))) (.node 33929515620 (.node 33862363920 (.leaf 33821433360) (.leaf 33887945520)) (.node 34016812830 (.leaf 33966550800) (.leaf 34104110040))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 32823750960 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 34789554800 (.node 34619579280 (.node 34553067120 (.node 34375701360 (.leaf 34259305080) .empty) (.leaf 34614462960)) (.node 34737823120 (.leaf 34686091440) (.leaf 34763688960))) (.node 34918884000 (.node 34841286480 (.leaf 34815420640) (.leaf 34893018160)) (.node 34982372880 (.leaf 34955640720) (.leaf 35006181210))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 35574935760 (.node 35351213040 (.node 35284700880 (.node 35278654320 (.leaf 35151676560) .empty) (.leaf 35306871600)) (.node 35384469120 (.leaf 35366562000) (.leaf 35423267880))) (.node 36000684720 (.node 35836360560 (.leaf 35617261680) (.leaf 35850054240)) (.node 36047032560 (.leaf 36016334640) (.leaf 36082846800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 35093478420 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 34220506320 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 31865193360 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 27857509680 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 19421550720 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 29 43 15364308960) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (29 * maximumGapScale : ℕ) 21
      (43 * (maximumGapScale / 10) : ℕ) 12338005680 =
      [0, 0, 2327925600, 2793510720, 2793510720, 3259095840, 3259095840, 7914947040, 7914947040, 23279256000, 23279256000, 25607181600, 25607181600, 30728617920, 30728617920, 38177979840, 38177979840, 45161756640, 45161756640, 60526065600, 60526065600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 29 43 12338005680 = 15364308960 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 29 43 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 29 43 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 29 43 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 29 43 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 29 43 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 29 43 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 29 43 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 29 43 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 29 43 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 29 43 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 29 43 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 29 43 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 29 43 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 29 43 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 29 43 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 29 43 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 29 43 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 29 43 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 29 43 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 29 43 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 29 43 20 phases = true := by
  decide +kernel

theorem exactSample_29_43 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((43 : ℕ) : ℝ)/10) =
      ((15364308960 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 29 43 (by decide) 15364308960 12338005680 phases ?_ phasesBound witnessGap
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
