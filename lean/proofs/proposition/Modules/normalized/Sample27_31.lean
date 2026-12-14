import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 613725840 (.node 299304720 (.node 41081040 (.leaf 21162960) (.leaf 232792560)) (.node 397116720 (.leaf 317444400) .empty)) (.node 931170240 (.node 698377680 (.leaf 624864240) (.leaf 764889840)) (.node 1047566520 (.leaf 1018467450) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1825583760 (.node 1396755360 (.node 1163962800 (.leaf 1105764660) (.leaf 1263731040)) (.node 1629547920 (.leaf 1430011440) .empty)) (.node 2137458960 (.node 1895596560 (.leaf 1862340480) (.leaf 2095133040)) (.node 2228157360 (.leaf 2211529320) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1097450640 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2730021840 (.node 2444321880 (.node 2386123740 (.leaf 2327925600) (.leaf 2433740400)) (.node 2693742480 (.leaf 2560718160) .empty)) (.node 2954674800 (.node 2860022880 (.leaf 2793510720) (.leaf 2883046320)) (.node 3097931760 (.leaf 3026303280) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3382338960 (.node 3322584720 (.node 3259095840 (.leaf 3241188720) (.leaf 3312817200)) (.node 3375492120 (.leaf 3358864080) .empty)) (.node 3579185610 (.node 3491888400 (.leaf 3384445680) .empty) (.node 3666482820 (.leaf 3608284680) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3169560240 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2298826530 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4290034320 (.node 3932969040 (.node 3824449200 (.leaf 3738374640) (.leaf 3841077240)) (.node 4094410320 (.leaf 3957473520) .empty)) (.node 4772247480 (.node 4622595120 (.leaf 4423058640) (.leaf 4655851200)) (.node 4888643760 (.leaf 4788875520) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5420741040 (.node 5133688560 (.node 5005040040 (.leaf 4955155920) (.leaf 5121436320)) (.node 5354228880 (.leaf 5142599280) .empty)) (.node 5753301840 (.node 5735162160 (.leaf 5438880720) .empty) (.node 6031443600 (.leaf 5819814000) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4946841900 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6385167360 (.node 6285399120 (.node 6218886960 (.leaf 6169002840) (.leaf 6227200980)) (.node 6327725040 (.leaf 6314498190) .empty)) (.node 6717728160 (.node 6518191680 (.leaf 6401795400) (.leaf 6551447760)) (.node 6750984240 (.leaf 6723596880) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7449361920 (.node 7332965640 (.node 7216569360 (.leaf 7079632560) (.leaf 7241073840)) (.node 7435668240 (.leaf 7349593680) .empty)) (.node 7594857270 (.node 7565758200 (.leaf 7507560060) .empty) (.node 7717968720 (.leaf 7682154480) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 6884008560 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6052606560 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3724680960 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 8147739600 (.node 7932854160 (.node 7851458160 (.leaf 7791703920) (.leaf 7861225680)) (.node 8076111120 (.leaf 8004482640) .empty)) (.node 8441793360 (.node 8314020000 (.leaf 8219368080) (.leaf 8380532160)) (.node 8480300400 (.leaf 8444021040) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 9078909840 (.node 8875216350 (.node 8787919140 (.leaf 8740302480) (.leaf 8846117280)) (.node 9036583920 (.leaf 8962513560) .empty)) (.node 9544494960 (.node 9311702400 (.leaf 9278446320) .empty) (.node 9744031440 (.leaf 9660891240) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 8613324720 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 10242872640 (.node 10076592240 (.node 10010080080 (.leaf 9910311840) (.leaf 10068278220)) (.node 10155575430 (.leaf 10126476360) .empty)) (.node 10549178640 (.node 10420890480 (.leaf 10409153040) (.leaf 10475665200)) (.node 10856598480 (.leaf 10776926160) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 11435934510 (.node 11207298960 (.node 11132961840 (.leaf 10941250320) (.leaf 11152879920)) (.node 11406835440 (.leaf 11348637300) .empty)) (.node 11523231720 (.node 11488997520 (.leaf 11449161360) .empty) (.node 11672884080 (.leaf 11639628000) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 10874738160 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 9777287520 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 12338005680 (.node 12005444880 (.node 11839164480 (.leaf 11749898160) (.leaf 11872420560)) (.node 12105213120 (.leaf 12041724240) .empty)) (.node 12687194520 (.node 12624519600 (.leaf 12552891120) (.leaf 12628996380)) (.node 12767776560 (.leaf 12696148080) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 26072766720 (.node 25882300080 (.node 25839974160 (.leaf 25781776020) (.leaf 25869073230)) (.node 25956370440 (.leaf 25922136240) .empty)) (.node 26272303200 (.node 26178581520 (.leaf 26106022800) .empty) (.node 26305559280 (.leaf 26278171920) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 12803590800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 27120333240 (.node 27057658320 (.node 26771144400 (.leaf 26538351840) (.leaf 27003936960)) (.node 27089702640 (.leaf 27062135100) .empty)) (.node 27236729520 (.node 27149432310 (.leaf 27129286800) (.leaf 27200915280)) (.node 27344172240 (.leaf 27272543760) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 28034875440 (.node 27868595040 (.node 27559057680 (.leaf 27487429200) (.leaf 27702314640)) (.node 27998596080 (.leaf 27935107200) .empty)) (.node 28290422160 (.node 28201155840 (.leaf 28167899760) .empty) (.node 28342494180 (.leaf 28294877520) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 27415800720 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 26438583600 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 11745442800 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 7789597200 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 28887440400 (.node 28633484880 (.node 28517088600 (.leaf 28400692320) (.leaf 28591158960)) (.node 28833021360 (.leaf 28691683020) .empty)) (.node 29183721840 (.node 29099070000 (.leaf 28907358480) (.leaf 29165582160)) (.node 29564655120 (.leaf 29263394160) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 29975465520 (.node 29913843960 (.node 29797447680 (.leaf 29631167280) (.leaf 29884744890)) (.node 29972042100 (.leaf 29963728080) .empty)) (.node 30397807440 (.node 30263032800 (.leaf 30030240240) (.leaf 30296288880)) (.node 30707454960 (.leaf 30495825360) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 29619429840 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 31227459120 (.node 31077806760 (.node 30961410480 (.leaf 30761874000) (.leaf 31003736400)) (.node 31194203040 (.leaf 31165103970) .empty)) (.node 31560019920 (.node 31300017840 (.leaf 31252401180) (.leaf 31426995600)) (.node 31598526960 (.leaf 31596299280) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 32250723120 (.node 32035837680 (.node 31892580720 (.leaf 31726300320) (.leaf 31964209200)) (.node 32179094640 (.leaf 32107466160) .empty)) (.node 32393980080 (.node 32358165840 (.leaf 32322351600) .empty) (.node 32474562120 (.leaf 32445463050) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 31659788160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 30728617920 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 33289336080 (.node 32823750960 (.node 32604652080 (.leaf 32590958400) (.leaf 32690726640)) (.node 33156311760 (.leaf 32960687760) .empty)) (.node 33522128640 (.node 33322592160 (.leaf 33316723440) (.leaf 33488872560)) (.node 33655152960 (.leaf 33638524920) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 33871317480 (.node 33754921200 (.node 33712595280 (.leaf 33705912240) (.leaf 33725822130)) (.node 33821433360 (.leaf 33813119340) .empty)) (.node 34220506320 (.node 34008876720 (.leaf 33987713760) .empty) (.node 34305158160 (.leaf 34287018480) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 33672759120 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 35035280280 (.node 34906631760 (.node 34802487720 (.leaf 34686091440) (.leaf 34897721040)) (.node 35006181210 (.leaf 34918884000) .empty)) (.node 35251444800 (.node 35093478420 (.leaf 35085164400) (.leaf 35151676560)) (.node 35384469120 (.leaf 35268072840) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 36373837500 (.node 36215871120 (.node 36082846800 (.leaf 35617261680) (.leaf 36199243080)) (.node 36315639360 (.leaf 36301945680) .empty)) (.node 36548431920 (.node 36432035640 (.leaf 36421454160) .empty) (.node 36681456240 (.leaf 36657981360) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 35417725200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 34601439600 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 32532760260 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 37014017040 (.node 36847736640 (.node 36781224480 (.leaf 36727503120) (.leaf 36799131600)) (.node 36942388560 (.leaf 36870760080) .empty)) (.node 37228902480 (.node 37157274000 (.leaf 37085645520) (.leaf 37180297440)) (.node 37310298480 (.leaf 37246809600) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 37741493790 (.node 37606579920 (.node 37479602160 (.leaf 37370052720) (.leaf 37595998440)) (.node 37712394720 (.leaf 37654196580) .empty)) (.node 37945187280 (.node 37828791000 (.leaf 37812162960) .empty) (.node 38214736560 (.leaf 38144723760) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 37346577840 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 38942869680 (.node 38776589280 (.node 38643564960 (.leaf 38610308880) (.leaf 38759961240)) (.node 38934555660 (.leaf 38876357520) .empty)) (.node 39275430480 (.node 39021852870 (.leaf 38992753800) (.leaf 39109150080)) (.node 39426594480 (.leaf 39341942640) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 40214914740 (.node 40019157360 (.node 39807527760 (.leaf 39741015600) (.leaf 39999239280)) (.node 40206600720 (.leaf 40040320320) .empty)) (.node 40315438800 (.node 40302211950 (.leaf 40273112880) .empty) (.node 40355274960 (.leaf 40322121840) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 39722875920 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 38410772400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 40871722320 (.node 40705441920 (.node 40539161520 (.leaf 40505905440) (.leaf 40611720240)) (.node 40738698000 (.leaf 40711310640) .empty)) (.node 41204283120 (.node 41067346320 (.leaf 40971490560) (.leaf 41087886840)) (.node 41437075680 (.leaf 41337307440) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 41705682480 (.node 41582571030 (.node 41553471960 (.leaf 41522841360) (.leaf 41562425520)) (.node 41669868240 (.leaf 41634054000) .empty)) (.node 41920567920 (.node 41848939440 (.leaf 41777310960) .empty) (.node 42063824880 (.leaf 41992196400) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 41495273820 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 42728016240 (.node 42468014160 (.node 42368245920 (.leaf 42301733760) (.leaf 42431734800)) (.node 42634294560 (.leaf 42601038480) .empty)) (.node 42862930110 (.node 42800574960 (.leaf 42775632900) (.leaf 42833831040)) (.node 43024297680 (.leaf 42950227320) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 43997793840 (.node 43630226640 (.node 43320579120 (.leaf 43266160080) (.leaf 43532208720)) (.node 43765001280 (.leaf 43696532880) .empty)) (.node 44064306000 (.node 44055991980 (.leaf 44052568560) .empty) (.node 44230586400 (.leaf 44114190120) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 43066623600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 42135453360 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 40389509160 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 36717735600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 28367436240 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 27 31 14765699520) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (27 * maximumGapScale : ℕ) 21
      (31 * (maximumGapScale / 10) : ℕ) 38610308880 =
      [0, 3658168800, 4655851200, 5986094400, 7781922720, 10774969920, 11373579360, 17027112960, 19621087200, 22015524960, 23611816800, 23611816800, 38377516320, 44363610720, 46358975520, 46691536320, 48952949760, 49551559200, 55338117120, 56335799520, 59860944000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 27 31 38610308880 = 14765699520 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 27 31 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 27 31 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 27 31 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 27 31 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 27 31 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 27 31 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 27 31 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 27 31 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 27 31 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 27 31 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 27 31 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 27 31 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 27 31 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 27 31 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 27 31 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 27 31 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 27 31 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 27 31 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 27 31 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 27 31 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 27 31 20 phases = true := by
  decide +kernel

theorem exactSample_27_31 :
    ramseyMaxGap ((27 : ℕ) : ℝ) 21 (((31 : ℕ) : ℝ)/10) =
      ((14765699520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 27 31 (by decide) 14765699520 38610308880 phases ?_ phasesBound witnessGap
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
