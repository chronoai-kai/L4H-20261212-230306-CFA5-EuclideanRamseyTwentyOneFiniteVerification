import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1081800720 (.node 529074000 (.node 317444400 (.leaf 232792560) (.leaf 465585120)) (.node 698377680 (.leaf 611080470) (.leaf 931170240))) (.node 1454953500 (.node 1363499280 (.leaf 1163962800) (.leaf 1430011440)) (.node 1563035760 (.leaf 1496523600) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2487204720 (.node 2095133040 (.node 1978736760 (.leaf 1862340480) (.leaf 2052807120)) (.node 2264436720 (.leaf 2250328080) (.leaf 2298826530))) (.node 3026303280 (.node 2715913200 (.leaf 2560718160) (.leaf 2871108240)) (.node 3092815440 (.leaf 3059559360) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1629547920 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3870176310 (.node 3491888400 (.node 3163240080 (.leaf 3142699560) (.leaf 3181498320)) (.node 3724680960 (.leaf 3576540240) (.leaf 3788169840))) (.node 4340896560 (.node 4006482480 (.leaf 3957473520) (.leaf 4190266080)) (.node 4500656160 (.leaf 4423058640) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5237832600 (.node 4755619440 (.node 4689107280 (.leaf 4622595120) (.leaf 4714049340)) (.node 5121436320 (.leaf 4888643760) .empty)) (.node 5509423920 (.node 5311902960 (.leaf 5244679440) (.leaf 5354228880)) (.node 5587021440 (.leaf 5523532560) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4597653060 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3126071520 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6440594160 (.node 6318655200 (.node 6130204080 (.leaf 5975009040) (.leaf 6285399120)) (.node 6401795400 (.leaf 6351911280) (.leaf 6422335920))) (.node 7047265680 (.node 6835636080 (.leaf 6750984240) (.leaf 6983776800)) (.node 7216569360 (.leaf 7129272150) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7973145180 (.node 7759752000 (.node 7449361920 (.leaf 7332965640) (.leaf 7682154480)) (.node 7881690960 (.leaf 7856748900) (.leaf 7948203120))) (.node 8380532160 (.node 8147739600 (.leaf 8014715280) (.leaf 8264135880)) (.node 8503775280 (.leaf 8496928440) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7265578320 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9511238880 (.node 8846117280 (.node 8782628400 (.leaf 8613324720) (.leaf 8784856080)) (.node 9389299920 (.leaf 9078909840) (.leaf 9428098680))) (.node 9660891240 (.node 9577751040 (.leaf 9544494960) (.leaf 9611007120)) (.node 9699690000 (.leaf 9681431760) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10592061480 (.node 10475665200 (.node 10306361520 (.leaf 10242872640) (.leaf 10388367990)) (.node 10585214640 (.leaf 10517991120) .empty)) (.node 11074274640 (.node 10941250320 (.leaf 10708457760) (.leaf 11018847840)) (.node 11140786800 (.leaf 11115844740) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10010080080 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8570998800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5819814000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11872420560 (.node 11639628000 (.node 11273811120 (.leaf 11232241020) (.leaf 11406835440)) (.node 11762871120 (.leaf 11756024280) (.leaf 11830094640))) (.node 12105213120 (.node 12041724240 (.leaf 11959717770) (.leaf 12043951920)) (.node 12648395760 (.leaf 12338005680) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 25806718080 (.node 25703037360 (.node 12803590800 (.leaf 12770334720) (.leaf 25684779120)) (.node 25740205920 (.leaf 25723577880) (.leaf 25773462000))) (.node 26305559280 (.node 25995169200 (.leaf 25839974160) (.leaf 26150364240)) (.node 26421955560 (.leaf 26379072720) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 12687194520 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 27236729520 (.node 26813470320 (.node 26615949360 (.leaf 26606820240) (.leaf 26771144400)) (.node 27003936960 (.leaf 26887540680) (.leaf 27025099920))) (.node 27411323940 (.node 27303241680 (.leaf 27294927660) (.leaf 27369753840)) (.node 27502778160 (.leaf 27436266000) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 28548833040 (.node 28167899760 (.node 27898350480 (.leaf 27784476720) (.leaf 27935107200)) (.node 28400692320 (.leaf 28337203440) .empty)) (.node 28982673720 (.node 28866277440 (.leaf 28633484880) (.leaf 28966045680)) (.node 29032557840 (.leaf 28999301760) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 27702314640 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 26567450910 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 30030240240 (.node 29719850160 (.node 29254265040 (.leaf 29099070000) (.leaf 29564655120)) (.node 29865916080 (.leaf 29826546750) (.leaf 29875045200))) (.node 30263032800 (.node 30146636520 (.leaf 30072566160) (.leaf 30185435280)) (.node 30495825360 (.leaf 30284195760) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 31157446320 (.node 30695361840 (.node 30628849680 (.leaf 30562337520) (.leaf 30670419780)) (.node 31043572560 (.leaf 30961410480) .empty)) (.node 31659788160 (.node 31426995600 (.leaf 31194203040) (.leaf 31596299280)) (.node 31892580720 (.leaf 31807928880) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 30554023500 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 32676724080 (.node 32258397600 (.node 32225141520 (.leaf 32125373280) (.leaf 32241769560)) (.node 32358165840 (.leaf 32291653680) (.leaf 32513360880))) (.node 33125011920 (.node 32978946000 (.leaf 32823750960) (.leaf 33085642590)) (.node 33289336080 (.leaf 33134141040) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 33821433360 (.node 33543291600 (.node 33444531120 (.leaf 33405732360) (.leaf 33522128640)) (.node 33813119340 (.leaf 33754921200) .empty)) (.node 34220506320 (.node 33929515620 (.leaf 33887945520) (.leaf 33954457680)) (.node 34656992370 (.leaf 34453298880) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 33331662000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 31947355440 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 29065813920 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11207298960 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 35450981280 (.node 35151676560 (.node 34918884000 (.leaf 34763688960) (.leaf 35067024720)) (.node 35278654320 (.leaf 35206451280) (.leaf 35384469120))) (.node 35550749520 (.node 35500865400 (.leaf 35484237360) (.leaf 35517493440)) (.node 35772456720 (.leaf 35617261680) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 36703626960 (.node 36384107760 (.node 36238041840 (.leaf 36082846800) (.leaf 36344738430)) (.node 36548431920 (.leaf 36393236880) (.leaf 36590757840))) (.node 37072215180 (.node 36802387440 (.leaf 36781224480) (.leaf 37014017040)) (.node 37147041360 (.leaf 37080529200) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 35935819920 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 37945187280 (.node 37479602160 (.node 37287890640 (.leaf 37213553520) (.leaf 37455097680)) (.node 37712394720 (.leaf 37595998440) (.leaf 37916088210))) (.node 38410772400 (.node 38177979840 (.leaf 38022784800) (.leaf 38326120560)) (.node 38537750160 (.leaf 38465547120) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 39652332720 (.node 38776589280 (.node 38743333200 (.leaf 38710077120) (.leaf 38759961240)) (.node 39341942640 (.leaf 38876357520) .empty)) (.node 40040320320 (.node 39849853680 (.leaf 39807527760) (.leaf 39962722800)) (.node 40273112880 (.leaf 40061483280) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 38643564960 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 37188611460 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 40855094280 (.node 40472649360 (.node 40406137200 (.leaf 40339625040) (.leaf 40447707300)) (.node 40714193520 (.leaf 40546986480) (.leaf 40738698000))) (.node 41281880640 (.node 41175184050 (.leaf 40971490560) (.leaf 41204283120)) (.node 41669868240 (.leaf 41585216400) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 42035685120 (.node 41969172960 (.node 41902660800 (.leaf 41796846000) (.leaf 41935916880)) (.node 42019057080 (.leaf 42002429040) .empty)) (.node 42628425840 (.node 42233471280 (.leaf 42135453360) (.leaf 42601038480)) (.node 43066623600 (.leaf 42911428560) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 41724642960 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 43806082320 (.node 43590406860 (.node 43320579120 (.leaf 43299416160) (.leaf 43532208720)) (.node 43665233040 (.leaf 43598720880) (.leaf 43706803140))) (.node 44434279890 (.node 44114190120 (.leaf 43997793840) (.leaf 44230586400)) (.node 44579775240 (.leaf 44463378960) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 45261524880 (.node 45161756640 (.node 44928964080 (.leaf 44851366560) (.leaf 45055941840)) (.node 45228268800 (.leaf 45195012720) .empty)) (.node 45860134320 (.node 45394549200 (.leaf 45278152920) (.leaf 45492567120)) (.node 46005629670 (.leaf 45887521680) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 44844312240 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 43221818640 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 40331311020 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 46924328880 (.node 46579674960 (.node 46480914480 (.leaf 46325719440) (.leaf 46558512000)) (.node 46849502700 (.leaf 46791304560) (.leaf 46857816720))) (.node 47373285960 (.node 47065178160 (.leaf 47011844880) (.leaf 47256889680)) (.node 47693375730 (.leaf 47489682240) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 48487364640 (.node 48188059920 (.node 48103408080 (.leaf 47968961040) (.leaf 48110462400)) (.node 48420852480 (.leaf 48315037680) (.leaf 48454108560))) (.node 49119230160 (.node 48537248760 (.leaf 48520620720) (.leaf 48653645040)) (.node 49264725510 (.leaf 49146617520) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 47722474800 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 50050400400 (.node 49838770800 (.node 49740010320 (.leaf 49584815280) (.leaf 49817607840)) (.node 49983888240 (.leaf 49895205360) (.leaf 49992202260))) (.node 50270940720 (.node 50116912560 (.leaf 50108598540) (.leaf 50183424720)) (.node 50515985520 (.leaf 50360790480) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 51679948320 (.node 51369558240 (.node 50981570640 (.leaf 50748778080) (.leaf 51228056880)) (.node 51574133520 (.leaf 51447155760) .empty)) (.node 51790218480 (.node 51746460480 (.leaf 51713204400) (.leaf 51785763120)) (.node 51912740880 (.leaf 51796344600) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 50632381800 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 49429620240 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 53097866640 (.node 52727514840 (.node 52523821350 (.leaf 52405713360) (.leaf 52688716080)) (.node 52999106160 (.leaf 52843911120) (.leaf 53076703680))) (.node 53309496240 (.node 53242984080 (.leaf 53154301200) (.leaf 53251298100)) (.node 53376008400 (.leaf 53367694380) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 54706251600 (.node 53891477640 (.node 53658685080 (.leaf 53619886320) (.leaf 53775081360)) (.node 54487152720 (.leaf 54240666480) .empty)) (.node 54939044160 (.node 54833229360 (.leaf 54822647880) (.leaf 54905788080)) (.node 55005556320 (.leaf 54972300240) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 53442520560 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 56103006960 (.node 55637421840 (.node 55055440440 (.leaf 55049314320) (.leaf 55171836720)) (.node 55947811920 (.leaf 55782917190) (.leaf 55986610680))) (.node 56413397040 (.node 56335799520 (.leaf 56258202000) (.leaf 56356962480)) (.node 56510393940 (.leaf 56502079920) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 57499762320 (.node 57034177200 (.node 56635104240 (.leaf 56626790220) (.leaf 56878982160)) (.node 57354266970 (.leaf 57150573480) .empty)) (.node 58092325200 (.node 57965347440 (.leaf 57746248560) (.leaf 58081743720)) (.node 58198140000 (.leaf 58164883920) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 56568592080 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 55044858960 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 52378326000 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 46170524400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 34686091440 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 39 7 20640940320) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (39 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 53154301200 =
      [0, 2017535520, 3414290880, 7449361920, 10087677600, 15209113920, 16295479200, 25141596480, 25917571680, 31814983200, 32280568320, 33677323680, 35229274080, 35384469120, 36005249280, 36005249280, 56646189600, 58663725120, 68751402720, 76355959680, 78063105120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 39 7 53154301200 = 20640940320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 39 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 39 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 39 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 39 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 39 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 39 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 39 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 39 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 39 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 39 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 39 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 39 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 39 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 39 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 39 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 39 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 39 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 39 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 39 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 39 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 39 7 20 phases = true := by
  decide +kernel

theorem exactSample_39_7 :
    ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((20640940320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 39 7 (by decide) 20640940320 53154301200 phases ?_ phasesBound witnessGap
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
