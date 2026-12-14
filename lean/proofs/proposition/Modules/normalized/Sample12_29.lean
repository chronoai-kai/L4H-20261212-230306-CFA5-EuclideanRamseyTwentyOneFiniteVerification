import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 199536480 (.node 53721360 (.node 33256080 (.leaf 0) .empty) (.node 77597520 (.leaf 66512160) .empty)) (.node 317444400 (.node 260179920 (.leaf 232792560) .empty) (.node 349188840 (.leaf 340235280) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 662563440 (.node 465585120 (.node 444422160 (.leaf 376049520) .empty) (.node 631865520 (.leaf 571399920) .empty)) (.node 835314480 (.node 698377680 (.leaf 665121600) .empty) (.leaf 845404560)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 365816880 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1114953840 (.node 984891600 (.node 964426320 (.leaf 931170240) .empty) (.node 1086365280 (.leaf 1008767760) .empty)) (.node 1163962800 (.node 1130706720 (.leaf 1121636880) .empty) (.node 1248614640 (.leaf 1191350160) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 1547385840 (.node 1319157840 (.node 1296987120 (.leaf 1271405520) .empty) (.node 1396755360 (.leaf 1375592400) .empty)) (.node 1593733680 (.node 1563035760 (.leaf 1551950400) .empty) (.leaf 1596291840)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1263731040 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 853572720 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 1903421520 (.node 1862340480 (.node 1784742960 (.leaf 1729316160) .empty) (.node 1895596560 (.leaf 1880247600) .empty)) (.node 1978736760 (.node 1939938000 (.leaf 1925829360) .empty) (.node 2052807120 (.leaf 2017535520) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 2250328080 (.node 2194901280 (.node 2179784880 (.leaf 2095133040) .empty) (.node 2228157360 (.leaf 2202575760) .empty)) (.node 2327925600 (.node 2315673360 (.leaf 2306762640) .empty) (.leaf 2444321880)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 2061876960 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 2638315680 (.node 2524903920 (.node 2494206000 (.leaf 2489089680) .empty) (.node 2585222640 (.leaf 2560718160) .empty)) (.node 2811417840 (.node 2793510720 (.leaf 2660486400) .empty) (.node 2834591760 (.leaf 2826766800) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 3103900800 (.node 2983977360 (.node 2909907000 (.leaf 2871108240) .empty) (.node 3092815440 (.leaf 3026303280) .empty)) (.node 3133746000 (.node 3126071520 (.leaf 3110955120) .empty) (.leaf 3181498320)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 2856999600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 2478556080 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 1629547920 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 3491888400 (.node 3375492120 (.node 3336693360 (.leaf 3259095840) .empty) (.node 3425376240 (.leaf 3420259920) .empty)) (.node 3591656640 (.node 3569485920 (.leaf 3546663120) .empty) (.node 3724680960 (.leaf 3661192080) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 3957473520 (.node 3788169840 (.node 3785942160 (.leaf 3757937040) .empty) (.node 3915147600 (.leaf 3841077240) .empty)) (.node 4055491440 (.node 4029102000 (.leaf 4023985680) .empty) (.leaf 4057241760)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 3742588080 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 4423058640 (.node 4267863600 (.node 4190266080 (.leaf 4121797680) .empty) (.node 4356546480 (.leaf 4351430160) .empty)) (.node 4592362320 (.node 4477833360 (.leaf 4465384560) .empty) (.node 4637944080 (.leaf 4622595120) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 9580309200 (.node 9428098680 (.node 9407558160 (.leaf 9389299920) .empty) (.node 9577751040 (.leaf 9544494960) .empty)) (.node 9710775360 (.node 9671472720 (.leaf 9667017360) .empty) (.leaf 9763593840)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 4655851200 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 4112668560 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 9936566640 (.node 9877055760 (.node 9866823120 (.leaf 9798450480) .empty) (.node 9925428240 (.leaf 9893683800) .empty)) (.node 10119629520 (.node 10043336160 (.leaf 10010080080) .empty) (.node 10176360480 (.leaf 10165275120) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 10475665200 (.node 10320470160 (.node 10242872640 (.leaf 10209616560) .empty) (.node 10398067680 (.leaf 10359268920) .empty)) (.node 10641945600 (.node 10630860240 (.leaf 10602642960) .empty) (.leaf 10694764080)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 10189151280 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 10941250320 (.node 10808226000 (.node 10797993360 (.leaf 10729620720) .empty) (.node 10863652800 (.leaf 10824854040) .empty)) (.node 11084507280 (.node 11074274640 (.leaf 11050799760) .empty) (.node 11107530720 (.leaf 11096445360) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 11329237920 (.node 11240555040 (.node 11174042880 (.leaf 11137286160) .empty) (.node 11279857680 (.leaf 11251640400) .empty)) (.node 11562030480 (.node 11533813200 (.leaf 11406835440) .empty) (.leaf 11573115840)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 11120321520 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 10708457760 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 9777287520 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 3190627440 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 11950018080 (.node 11739396240 (.node 11729163600 (.leaf 11706140160) .empty) (.node 11872420560 (.leaf 11762871120) .empty)) (.node 12038700960 (.node 12015677520 (.leaf 12005444880) .empty) (.node 12105213120 (.leaf 12084050160) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 12464983440 (.node 12338005680 (.node 12211027920 (.leaf 12182810640) .empty) (.node 12454401960 (.leaf 12415603200) .empty)) (.node 12604054320 (.node 12570798240 (.leaf 12493200720) .empty) (.leaf 12607554960)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 12171725280 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 12877104240 (.node 12670566480 (.node 12648395760 (.leaf 12637310400) .empty) (.node 12803590800 (.leaf 12694041360) .empty)) (.node 12936615120 (.node 12919987080 (.leaf 12881188320) .empty) (.node 13015220400 (.leaf 12946847760) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 13269175920 (.node 13142198160 (.node 13102895520 (.leaf 13050077040) .empty) (.node 13235919840 (.leaf 13233361680) .empty)) (.node 13424370960 (.node 13406112720 (.leaf 13385572200) .empty) (.leaf 13501968480)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 13036383360 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 12624519600 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 13819412880 (.node 13579566000 (.node 13568480640 (.leaf 13555689840) .empty) (.node 13734761040 (.leaf 13701504960) .empty)) (.node 13878018000 (.node 13867785360 (.leaf 13851157320) .empty) (.node 13967553600 (.leaf 13946390640) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 14200346160 (.node 14077823760 (.node 14073368400 (.leaf 14034065760) .empty) (.node 14167090080 (.leaf 14164531920) .empty)) (.node 14347373040 (.node 14337282960 (.leaf 14316742440) .empty) (.leaf 14355541200)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 13981247280 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 14665931280 (.node 14510736240 (.node 14486860080 (.leaf 14466394800) .empty) (.node 14632675200 (.leaf 14623605360) .empty)) (.node 14773374000 (.node 14750583120 (.leaf 14693318640) .empty) (.node 14877560880 (.leaf 14798955600) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 15098260320 (.node 15053918880 (.node 15049354320 (.leaf 15004538640) .empty) (.node 15095702160 (.leaf 15065004240) .empty)) (.node 15286711440 (.node 15231284640 (.leaf 15131516400) .empty) (.leaf 15364308960)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 14898723840 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 14433138720 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 13535224560 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 15554775600 (.node 15441906480 (.node 15418030320 (.leaf 15397565040) .empty) (.node 15548092560 (.leaf 15519504000) .empty)) (.node 15624488880 (.node 15597101520 (.leaf 15563845440) .empty) (.node 15696869760 (.leaf 15681753360) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 15946290360 (.node 15808731120 (.node 15752296560 (.leaf 15730125840) .empty) (.node 15829894080 (.leaf 15817641840) .empty)) (.node 15996174480 (.node 15985089120 (.leaf 15980524560) .empty) (.leaf 16026872400)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 15704544240 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 16336560240 (.node 16295479200 (.node 16162454880 (.leaf 16062686640) .empty) (.node 16328735280 (.leaf 16313386320) .empty)) (.node 16411875480 (.node 16373076720 (.leaf 16358968080) .empty) (.node 16528271760 (.leaf 16485945840) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 16683466800 (.node 16628040000 (.node 16612923600 (.leaf 16605869280) .empty) (.node 16661296080 (.leaf 16635714480) .empty)) (.node 16838661840 (.node 16761064320 (.leaf 16692595920) .empty) (.leaf 16877460600)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 16594783920 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 16029430560 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 17163160560 (.node 17018361360 (.node 16993856880 (.leaf 16927344720) .empty) (.node 17093625120 (.leaf 17071454400) .empty)) (.node 17259905520 (.node 17244556560 (.leaf 17226649440) .empty) (.node 17287910640 (.leaf 17267730480) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 17531070480 (.node 17417116080 (.node 17343045720 (.leaf 17304246960) .empty) (.node 17525954160 (.leaf 17459442000) .empty)) (.node 17559210240 (.node 17544093840 (.leaf 17537039520) .empty) (.leaf 17566884720)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 17290138320 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 17858514960 (.node 17769832080 (.node 17692234560 (.leaf 17623766160) .empty) (.node 17853398640 (.leaf 17808630840) .empty)) (.node 18024795360 (.node 17979801840 (.leaf 17925027120) .empty) (.node 18157819680 (.leaf 18094330800) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 18457124400 (.node 18335837520 (.node 18221308560 (.leaf 18191075760) .empty) (.node 18390612240 (.leaf 18348286320) .empty)) (.node 18545807280 (.node 18488630160 (.leaf 18462240720) .empty) (.leaf 18623404800)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 18175726800 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 17614637040 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 16922228400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 15382216080 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 11639628000 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 12 29 6285399120) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (12 * maximumGapScale : ℕ) 21
      (29 * (maximumGapScale / 10) : ℕ) 3724680960 =
      [0, 0, 6285399120, 6285399120, 6285399120, 8147739600, 8147739600, 8380532160, 11872420560, 11872420560, 13036383360, 13967553600, 13967553600, 16761064320, 16761064320, 17459442000, 17459442000, 18623404800, 21416915520, 21416915520, 24908803920] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 12 29 3724680960 = 6285399120 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 12 29 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 12 29 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 12 29 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 12 29 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 12 29 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 12 29 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 12 29 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 12 29 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 12 29 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 12 29 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 12 29 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 12 29 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 12 29 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 12 29 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 12 29 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 12 29 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 12 29 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 12 29 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 12 29 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 12 29 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 12 29 20 phases = true := by
  decide +kernel

theorem exactSample_12_29 :
    ramseyMaxGap ((12 : ℕ) : ℝ) 21 (((29 : ℕ) : ℝ)/10) =
      ((6285399120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 12 29 (by decide) 6285399120 3724680960 phases ?_ phasesBound witnessGap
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
