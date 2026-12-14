import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 402096240 (.node 116396280 (.node 77597520 (.node 58198140 (.leaf 41081040) .empty) (.leaf 87297210)) (.node 232792560 (.leaf 155195040) (.leaf 336255920))) (.node 698377680 (.node 543182640 (.node 498841200 (.leaf 432329040) .empty) (.leaf 565353360)) (.node 913263120 (.leaf 853572720) (.leaf 931170240))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1484052570 (.node 1218737520 (.node 1130706720 (.node 1034633600 (.leaf 952333200) .empty) (.leaf 1215694480)) (.node 1454953500 (.leaf 1307219760) (.leaf 1474352880))) (.node 1733011280 (.node 1551950400 (.leaf 1513151640) (.leaf 1629547920)) (.node 1829084400 (.leaf 1798851600) (.leaf 1895596560))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 943422480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2527462080 (.node 2310018480 (.node 2095133040 (.node 1962108720 (.leaf 1939938000) .empty) (.leaf 2250328080)) (.node 2349088560 (.leaf 2327925600) (.leaf 2431388960))) (.node 2871108240 (.node 2615492880 (.leaf 2560718160) (.leaf 2851708860)) (.node 2948705760 (.leaf 2909907000) (.leaf 2968105140))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3388425040 (.node 3292351920 (.node 3195606960 (.node 3129766640 (.leaf 3099816720) .empty) (.leaf 3225839760)) (.node 3336693360 (.leaf 3312817200) (.leaf 3358864080))) (.node 3724680960 (.node 3647083440 (.leaf 3491888400) (.leaf 3706773840)) (.node 3793149360 (.leaf 3745843920) (.leaf 3924217440))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3026303280 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1916061840 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4496572080 (.node 4335761430 (.node 4296080880 (.node 4267863600 (.leaf 4012248240) .empty) (.leaf 4306662360)) (.node 4364860500 (.leaf 4345461120) (.leaf 4423058640))) (.node 4689107280 (.node 4592362320 (.leaf 4526522000) (.leaf 4622595120)) (.node 4733448720 (.leaf 4709572560) (.leaf 4755619440))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5664618960 (.node 5142599280 (.node 5103529200 (.node 5043838800 (.leaf 4888643760) .empty) (.leaf 5121436320)) (.node 5320972800 (.leaf 5189904720) (.leaf 5354228880))) (.node 5742216480 (.node 5703417720 (.leaf 5692836240) (.leaf 5732516790)) (.node 5819814000 (.leaf 5761615860) (.leaf 5886326160))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4785180400 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6500284560 (.node 6130204080 (.node 6052606560 (.node 6019350480 (.leaf 5952838320) .empty) (.leaf 6106327920)) (.node 6285399120 (.leaf 6181935760) (.leaf 6440594160))) (.node 6652966320 (.node 6539354640 (.leaf 6518191680) (.leaf 6586660080)) (.node 6750984240 (.leaf 6717728160) (.leaf 7061374320))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7349593680 (.node 7158371220 (.node 7129272150 (.node 7109126640 (.leaf 7100173080) .empty) (.leaf 7138971840)) (.node 7283081520 (.leaf 7216569360) (.leaf 7320032720))) (.node 7526959440 (.node 7449361920 (.leaf 7416105840) (.leaf 7503083280)) (.node 7764316560 (.leaf 7682154480) (.leaf 7837349520))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7089591600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 5923277360 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3957473520 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 8526027510 (.node 8354666320 (.node 8114483520 (.node 8049721680 (.leaf 7983415440) .empty) (.leaf 8147739600)) (.node 8496928440 (.leaf 8486346960) (.leaf 8505882000))) (.node 8613324720 (.node 8555126580 (.leaf 8535727200) (.leaf 8574525960)) (.node 8716788080 (.leaf 8679836880) (.leaf 8746349040))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 9660891240 (.node 9234104880 (.node 9078909840 (.node 8899838640 (.leaf 8846117280) .empty) (.leaf 9161071920)) (.node 9511238880 (.leaf 9332865360) (.leaf 9544494960))) (.node 9902637360 (.node 9883102320 (.leaf 9751421680) (.leaf 9893683800)) (.node 9932482560 (.leaf 9922782870) (.leaf 9951881940))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 8812861200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 10475665200 (.node 10209616560 (.node 10143104400 (.node 10076592240 (.leaf 10010080080) .empty) (.leaf 10206115920)) (.node 10296594000 (.leaf 10242872640) (.leaf 10433339280))) (.node 10774969920 (.node 10630860240 (.leaf 10557827280) (.leaf 10729620720)) (.node 10941250320 (.leaf 10889518640) (.leaf 11148177040))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 11602871280 (.node 11368036680 (.node 11329237920 (.node 11299392720 (.leaf 11290439160) .empty) (.leaf 11348637300)) (.node 11473347600 (.leaf 11406835440) (.leaf 11539859760))) (.node 11735483760 (.node 11639628000 (.leaf 11606371920) (.leaf 11693349360)) (.node 11872420560 (.leaf 11830094640) (.leaf 11954582640))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 11279857680 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 9971281320 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 12725993280 (.node 12544932400 (.node 12302191440 (.node 12286274000 (.leaf 12171725280) .empty) (.leaf 12338005680)) (.node 12687194520 (.leaf 12676613040) (.leaf 12696148080))) (.node 12803590800 (.node 12764792040 (.leaf 12745392660) (.leaf 12774491730)) (.node 12936615120 (.leaf 12870102960) (.leaf 13003127280))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 13759265520 (.node 13568480640 (.node 13269175920 (.node 13226850000 (.leaf 13132239120) .empty) (.leaf 13424370960)) (.node 13698946800 (.leaf 13683029360) (.leaf 13734761040))) (.node 14083949880 (.node 14045151120 (.leaf 13941687760) (.leaf 14073368400)) (.node 14122748640 (.leaf 14092903440) (.leaf 14142148020))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 13036383360 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 14640065440 (.node 14399882640 (.node 14266858320 (.node 14200346160 (.leaf 14171247090) .empty) (.leaf 14333370480)) (.node 14528994480 (.leaf 14433138720) (.leaf 14623605360))) (.node 15131516400 (.node 14965236000 (.leaf 14821126320) (.leaf 15095702160)) (.node 15338443120 (.leaf 15156020880) (.leaf 15441906480))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 15706650960 (.node 15558302760 (.node 15530589360 (.node 15519504000 (.leaf 15489658800) .empty) (.leaf 15538903380)) (.node 15597101520 (.leaf 15568002450) (.leaf 15663613680))) (.node 16020360720 (.node 15855759920 (.leaf 15829894080) (.leaf 15925749840)) (.node 16062686640 (.leaf 16036820800) (.leaf 16217881680))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 15470123760 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 14161547400 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 12027615600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 7936110000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 16916259360 (.node 16735198480 (.node 16528271760 (.node 16492457520 (.leaf 16411875480) .empty) (.leaf 16570597680)) (.node 16866879120 (.leaf 16838661840) (.leaf 16886414160))) (.node 16993856880 (.node 16955058120 (.node 16935658740 (.leaf 16927344720) .empty) (.leaf 16964757810)) (.node 17103406320 (.leaf 17060369040) (.leaf 17226649440))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 17925027120 (.node 17495256240 (.node 17433576160 (.node 17417116080 (.leaf 17312415120) .empty) (.leaf 17459442000)) (.node 17758746720 (.leaf 17614637040) (.leaf 17889212880))) (.node 18313014720 (.node 18131953840 (.leaf 17967353040) (.leaf 18235417200)) (.node 18332414100 (.leaf 18324100080) (.leaf 18351813480))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 17252515280 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 18856197360 (.node 18623404800 (.node 18500161680 (.node 18457124400 (.leaf 18390612240) .empty) (.leaf 18545807280)) (.node 18709170480 (.leaf 18649270640) (.leaf 18813871440))) (.node 19166587440 (.node 19011392400 (.leaf 18892011600) (.leaf 19155502080)) (.node 19321782480 (.leaf 19285968240) (.leaf 19364108400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 39707759520 (.node 19729169460 (.node 19677818160 (.node 19632172560 (.leaf 19554575040) .empty) (.leaf 19720855440)) (.node 19787367600 (.leaf 19748568840) (.leaf 39664270800))) (.node 39936856960 (.node 39755796080 (.leaf 39752753040) (.leaf 39807527760)) (.node 40028068080 (.leaf 40019157360) (.leaf 40040320320))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 19528709200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 18361513170 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 40816295520 (.node 40539161520 (.node 40406137200 (.node 40273112880 (.leaf 40117917840) .empty) (.leaf 40472649360)) (.node 40635234640 (.leaf 40569394320) (.leaf 40738698000))) (.node 40913292420 (.node 40884193350 (.leaf 40855094280) (.leaf 40893893040)) (.node 40971490560 (.leaf 40930409520) (.leaf 41049088080))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 41669868240 (.node 41415912720 (.node 41152551440 (.node 41119631280 (.leaf 41104514880) .empty) (.leaf 41204283120)) (.node 41454982800 (.leaf 41437075680) (.leaf 41514673200))) (.node 41966149680 (.node 41869404720 (.leaf 41802892560) (.leaf 41935916880)) (.node 42135453360 (.leaf 42031990000) (.leaf 42184462320))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 41061026160 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 42501270240 (.node 42329447160 (.node 42310047780 (.node 42290648400 (.leaf 42280948710) .empty) (.leaf 42327164880)) (.node 42445843440 (.leaf 42368245920) (.leaf 42457781520))) (.node 42833831040 (.node 42549306800 (.leaf 42516386640) (.leaf 42601038480)) (.node 42911428560 (.leaf 42851738160) (.leaf 43066623600))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 43581217680 (.node 43428745360 (.node 43362905040 (.node 43332672240 (.leaf 43266160080) .empty) (.leaf 43415812440)) (.node 43504821360 (.leaf 43460580240) (.leaf 43532208720))) (.node 43706803140 (.node 43677704070 (.leaf 43648605000) (.leaf 43687403760)) (.node 43726202520 (.leaf 43723920240) (.leaf 43765001280))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 43199647920 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 42251849640 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 40058227440 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 44596403280 (.node 43997793840 (.node 43913142000 (.node 43898025600 (.leaf 43854536880) .empty) (.leaf 43946062160)) (.node 44463378960 (.leaf 44230586400) (.leaf 44529891120))) (.node 44857335600 (.node 44759660400 (.leaf 44644439840) (.leaf 44825500720)) (.node 44928964080 (.leaf 44901576720) (.leaf 45045360360))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 45394549200 (.node 45251292240 (.node 45161756640 (.node 45122957880 (.leaf 45103558500) .empty) (.leaf 45239354160)) (.node 45309897360 (.leaf 45294780960) (.leaf 45342817520))) (.node 45860134320 (.node 45627341760 (.leaf 45549744240) (.leaf 45737611920)) (.node 45993158640 (.leaf 45926646480) (.leaf 46041195200))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 45084159120 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 46529412930 (.node 46442115720 (.node 46298332080 (.node 46254090960 (.leaf 46222256080) .empty) (.leaf 46325719440)) (.node 46500313860 (.leaf 46480914480) (.leaf 46519713240))) (.node 46691536320 (.node 46636109520 (.leaf 46558512000) (.leaf 46648047600)) (.node 46739572880 (.leaf 46706652720) (.leaf 46791304560))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 47650846320 (.node 47389914000 (.node 47256889680 (.node 47134367280 (.leaf 47024097120) .empty) (.leaf 47323401840)) (.node 47475988560 (.leaf 47437950560) (.leaf 47553171120))) (.node 47877669840 (.node 47722474800 (.leaf 47695087440) (.leaf 47838871080)) (.node 47916468600 (.leaf 47897069220) (.leaf 47926168290))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 46946499600 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 46156415760 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 48653645040 (.node 48136328240 (.node 48088291680 (.node 48044802960 (.leaf 48032864880) .empty) (.leaf 48103408080)) (.node 48343254960 (.leaf 48188059920) (.leaf 48394986640))) (.node 49047601680 (.node 48786669360 (.leaf 48720157200) (.leaf 48872743920)) (.node 49274425200 (.leaf 49119230160) (.leaf 49290761520))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 50050400400 (.node 49533083600 (.node 49352022720 (.node 49322923650 (.leaf 49313223960) .empty) (.leaf 49500163440)) (.node 49740010320 (.leaf 49584815280) (.leaf 49791742000))) (.node 50269499280 (.node 50166796680 (.leaf 50116912560) (.leaf 50183424720)) (.node 50515985520 (.leaf 50444357040) (.leaf 50671180560))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 49293824580 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 51188497360 (.node 50896918800 (.node 50719679010 (.node 50709979320 (.leaf 50690579940) .empty) (.leaf 50748778080)) (.node 50981570640 (.leaf 50929838960) (.leaf 51136765680))) (.node 51666254640 (.node 51513667920 (.leaf 51447155760) (.leaf 51580180080)) (.node 52067935920 (.leaf 51841112400) (.leaf 52087335300))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 52976935440 (.node 52378326000 (.node 52293674160 (.node 52145533440 (.leaf 52116434370) .empty) (.leaf 52326594320)) (.node 52843911120 (.leaf 52533521040) (.leaf 52910423280))) (.node 53394148080 (.node 53309496240 (.leaf 53237867760) (.leaf 53361227920)) (.node 53503490040 (.leaf 53484090660) (.leaf 53542288800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 52106734680 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 50687516880 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 47955267360 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 43842598800 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 16361991360 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 29 3 16295479200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (29 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 14200346160 =
      [0, 1396755360, 1862340480, 18157819680, 18157819680, 18623404800, 24676011360, 29331862560, 29331862560, 34918884000, 34918884000, 36315639360, 44230586400, 44230586400, 46558512000, 52611118560, 58198140000, 58198140000, 66578672160, 66578672160, 67044257280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 29 3 14200346160 = 16295479200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 29 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 29 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 29 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 29 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 29 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 29 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 29 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 29 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 29 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 29 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 29 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 29 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 29 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 29 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 29 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 29 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 29 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 29 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 29 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 29 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 29 3 20 phases = true := by
  decide +kernel

theorem exactSample_29_3 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((16295479200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 29 3 (by decide) 16295479200 14200346160 phases ?_ phasesBound witnessGap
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
