import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1163962800 (.node 529074000 (.node 232792560 (.leaf 0) (.leaf 447678000)) (.node 1041440400 (.leaf 698377680) .empty)) (.node 1745944200 (.node 1437836400 (.leaf 1396755360) .empty) (.node 2036934900 (.leaf 1891439550) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3026303280 (.node 2417461200 (.node 2327925600 (.leaf 2222110800) .empty) (.node 2775603600 (.leaf 2560718160) .empty)) (.node 3765762000 (.node 3724680960 (.leaf 3491888400) .empty) (.node 4219365150 (.leaf 4073869800) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2095133040 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 6052606560 (.node 4888643760 (.node 4655851200 (.leaf 4550036400) (.leaf 4745386800)) (.node 5819814000 (.leaf 5103529200) .empty)) (.node 6401795400 (.node 6243073200 (.leaf 6093687600) .empty) (.node 6547290750 (.leaf 6432426000) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7736929200 (.node 7073312400 (.node 6983776800 (.leaf 6877962000) .empty) (.node 7431454800 (.leaf 7216569360) .empty)) (.node 8570998800 (.node 8380532160 (.leaf 8147739600) .empty) (.node 8760351600 (.leaf 8729721000) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6692786100 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4364860500 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10010080080 (.node 9311702400 (.node 9078909840 (.leaf 9020711700) (.leaf 9205887600)) (.node 9544494960 (.leaf 9401238000) .empty)) (.node 10708457760 (.node 10475665200 (.leaf 10064854800) .empty) (.node 11057646600 (.leaf 10898924400) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12392780400 (.node 11729163600 (.node 11639628000 (.leaf 11533813200) .empty) (.node 12338005680 (.leaf 11872420560) .empty)) (.node 13226850000 (.node 13036383360 (.leaf 12803590800) .empty) (.node 13698946800 (.leaf 13385572200) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11406835440 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14720706000 (.node 14151337200 (.node 13967553600 (.leaf 13861738800) (.leaf 14057089200)) (.node 14665931280 (.leaf 14200346160) .empty)) (.node 15554775600 (.node 15364308960 (.leaf 15131516400) .empty) (.node 16026872400 (.leaf 15713497800) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16993856880 (.node 16385014800 (.node 16363947600 (.leaf 16295479200) .empty) (.node 16528271760 (.leaf 16479262800) .empty)) (.node 17750432700 (.node 17692234560 (.leaf 17459442000) .empty) (.node 17895928050 (.leaf 17882701200) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 16062686640 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13734761040 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8875216350 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18856197360 (.node 18623404800 (.node 18354798000 (.leaf 18041423400) (.leaf 18390612240)) (.node 18712940400 (.leaf 18691873200) .empty)) (.node 19787367600 (.node 19575738000 (.leaf 19321782480) .empty) (.node 20210626800 (.leaf 20078358300) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21019798800 (.node 20682723600 (.node 20369349000 (.leaf 20252952720) .empty) (.node 20951330400 (.leaf 20718537840) .empty)) (.node 21870248400 (.node 21649708080 (.leaf 21184122960) .empty) (.node 22115293200 (.leaf 21903663600) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20223853650 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23279256000 (.node 22697274600 (.node 22551779250 (.leaf 22538552400) (.leaf 22580878320)) (.node 23046463440 (.leaf 23010649200) .empty)) (.node 23744841120 (.node 23512048560 (.leaf 23347724400) .empty) (.node 24231589200 (.leaf 24198174000) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24990966000 (.node 24879704850 (.node 24866478000 (.leaf 24734209500) .empty) (.node 24980432400 (.leaf 24908803920) .empty)) (.node 25374389040 (.node 25338574800 (.leaf 25025200200) .empty) (.node 26072766720 (.leaf 25607181600) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 24443218800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22406283900 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 27318891600 (.node 27207630450 (.node 27062135100 (.leaf 26771144400) (.leaf 27194403600)) (.node 27308358000 (.leaf 27236729520) .empty)) (.node 27702314640 (.node 27666500400 (.leaf 27353125800) .empty) (.node 28051503480 (.leaf 27935107200) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 29589159600 (.node 29099070000 (.node 28887440400 (.leaf 28517088600) .empty) (.node 29564655120 (.leaf 29390060700) .empty)) (.node 29681051400 (.node 29646817200 (.leaf 29636283600) .empty) (.node 30030240240 (.leaf 29994426000) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 28400692320 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 31892580720 (.node 31215366000 (.node 30845014200 (.leaf 30728617920) .empty) (.node 31717986300 (.leaf 31426995600) .empty)) (.node 31974742800 (.node 31964209200 (.leaf 31917085200) .empty) (.node 32358165840 (.leaf 32008977000) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 33754921200 (.node 33172939800 (.node 33056543520 (.leaf 32908402800) .empty) (.node 33617984400 (.leaf 33543291600) .empty)) (.node 34292134800 (.node 34220506320 (.leaf 34045911900) .empty) (.node 35236328400 (.leaf 34918884000) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 32590958400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 30263032800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 26559514800 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17925027120 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 36373837500 (.node 36082846800 (.node 35871217200 (.leaf 35500865400) (.leaf 35945910000)) (.node 36261918000 (.leaf 36228342150) .empty)) (.node 37246809600 (.node 36620060400 (.leaf 36548431920) .empty) (.node 37564254000 (.leaf 37308070800) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 38589843600 (.node 38273835600 (.node 38199142800 (.leaf 37828791000) .empty) (.node 38556267750 (.leaf 38410772400) .empty)) (.node 38947986000 (.node 38876357520 (.leaf 38701763100) .empty) (.node 39574735200 (.leaf 39341942640) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 37712394720 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 40884193350 (.node 40527068400 (.node 40040320320 (.leaf 39892179600) (.leaf 40156716600)) (.node 40738698000 (.leaf 40601761200) .empty)) (.node 41204283120 (.node 41029688700 (.leaf 40917769200) .empty) (.node 41669868240 (.leaf 41275911600) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 43066623600 (.node 42368245920 (.node 42245002800 (.leaf 42220105200) .empty) (.node 42717434760 (.leaf 42484642200) .empty)) (.node 43357614300 (.node 43245694800 (.leaf 43212118950) .empty) (.node 43997793840 (.leaf 43532208720) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 41902660800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 39635996400 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 45540044550 (.node 44812567800 (.node 44572928400 (.leaf 44548030800) (.leaf 44696171520)) (.node 45394549200 (.leaf 45026982000) .empty)) (.node 45860134320 (.node 45685539900 (.leaf 45573620400) .empty) (.node 46325719440 (.leaf 46241067600) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 47354907600 (.node 47024097120 (.node 46900854000 (.leaf 46875956400) .empty) (.node 47256889680 (.leaf 47140493400) .empty)) (.node 47901546000 (.node 47722474800 (.leaf 47543403600) .empty) (.node 48568993200 (.leaf 48188059920) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 46558512000 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 50050400400 (.node 49228779600 (.node 49203882000 (.leaf 49119230160) .empty) (.node 49871329200 (.leaf 49584815280) .empty)) (.node 100391791500 (.node 100333593360 (.leaf 100206615600) .empty) (.node 100682782200 (.leaf 100537286850) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 101846745000 (.node 101381159880 (.node 101264763600 (.leaf 101031971040) .empty) (.node 101730348720 (.leaf 101387286000) .empty)) (.node 102195933840 (.node 101981048400 (.leaf 101899652400) .empty) (.node 102534541200 (.leaf 102428726400) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 100990890000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 48653645040 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 44230586400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 104058274320 (.node 103359896640 (.node 102719717100 (.leaf 102661518960) (.leaf 103010707800)) (.node 103950831600 (.leaf 103592689200) .empty)) (.node 104308974000 (.node 104227578000 (.leaf 104174670600) .empty) (.node 104756652000 (.leaf 104523859440) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 105920614800 (.node 105047642700 (.node 104989444560 (.leaf 104962057200) .empty) (.node 105687822240 (.leaf 105338633400) .empty)) (.node 106502596200 (.node 106386199920 (.leaf 106278757200) .empty) (.node 106636899600 (.leaf 106555503600) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 104862466800 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 107782955280 (.node 107289982800 (.node 107084577600 (.leaf 106851785040) (.leaf 107190392400)) (.node 107375568300 (.leaf 107317370160) .empty)) (.node 108714125520 (.node 108606682800 (.leaf 108248540400) .empty) (.node 108883429200 (.leaf 108830521800) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 109645295760 (.node 109412503200 (.node 109179710640 (.leaf 109106197200) .empty) (.node 109617908400 (.leaf 109557998550) .empty)) (.node 110576466000 (.node 110110880880 (.leaf 109703493900) .empty) (.node 111042051120 (.leaf 110934608400) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 108964825200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 106778271600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 112438806480 (.node 111740428800 (.node 111261150000 (.leaf 111211354800) (.leaf 111507636240)) (.node 112031419500 (.leaf 111885924150) .empty)) (.node 113369976720 (.node 113262534000 (.leaf 112904391600) .empty) (.node 113539280400 (.leaf 113486373000) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 115232317200 (.node 114359345100 (.node 114213849750 (.leaf 114068354400) .empty) (.node 114766732080 (.leaf 114497182800) .empty)) (.node 115814298600 (.node 115697902320 (.leaf 115590459600) .empty) (.node 115917001200 (.leaf 115867206000) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 113589075600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 117560242800 (.node 116687270700 (.node 116541775350 (.leaf 116396280000) .empty) (.node 117094657680 (.leaf 116825108400) .empty)) (.node 118142224200 (.node 118025827920 (.leaf 117918385200) .empty) (.node 118244926800 (.leaf 118195131600) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 120353753520 (.node 119422583280 (.node 119015196300 (.leaf 118869700950) .empty) (.node 120246310800 (.leaf 119888168400) .empty)) (.node 121052131200 (.node 120523057200 (.leaf 120470149800) .empty) (.node 123380056800 (.leaf 122216094000) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 118724205600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 116047091160 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 111158447400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 102634131600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 35384469120 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 63 5 32590958400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (63 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 50050400400 =
      [0, 0, 13967553600, 13967553600, 32590958400, 32590958400, 41902660800, 41902660800, 41902660800, 41902660800, 74493619200, 74493619200, 95444949600, 95444949600, 97772875200, 97772875200, 111740428800, 111740428800, 116396280000, 132691759200, 132691759200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 63 5 50050400400 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 63 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 63 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 63 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 63 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 63 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 63 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 63 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 63 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 63 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 63 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 63 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 63 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 63 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 63 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 63 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 63 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 63 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 63 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 63 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 63 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 63 5 20 phases = true := by
  decide +kernel

theorem exactSample_63_5 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 63 5 (by decide) 32590958400 50050400400 phases ?_ phasesBound witnessGap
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
