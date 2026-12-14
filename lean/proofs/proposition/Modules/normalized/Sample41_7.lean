import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 698377680 (.node 369729360 (.node 166280400 (.node 53721360 (.leaf 25865840) .empty) (.leaf 232792560)) (.node 494684190 (.leaf 486748080) (.leaf 659578920))) (.node 943422480 (.node 841634640 (.node 814773960 (.leaf 764889840) .empty) (.leaf 853572720)) (.node 1047566520 (.leaf 1008767760) (.leaf 1163962800))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2228157360 (.node 1681279600 (.node 1587222000 (.node 1496523600 (.leaf 1267426160) .empty) (.leaf 1665362160)) (.node 1821259440 (.leaf 1795828320) (.leaf 2095133040))) (.node 2508986480 (.node 2483120640 (.leaf 2327925600) (.leaf 2489089680)) (.node 2645370000 (.leaf 2560718160) (.leaf 2648015370))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1197218880 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3491888400 (.node 3284961680 (.node 2871108240 (.node 2826766800 (.leaf 2793510720) .empty) (.leaf 3200897700)) (.node 3336693360 (.leaf 3312817200) (.leaf 3425376240))) (.node 3918674760 (.node 3753780030 (.leaf 3745843920) (.leaf 3802278480)) (.node 4023985680 (.leaf 3957473520) (.leaf 4112668560))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4940375440 (.node 4755619440 (.node 4456314720 (.node 4423058640 (.leaf 4306662360) .empty) (.leaf 4526522000)) (.node 4846317840 (.leaf 4803991920) (.leaf 4924458000))) (.node 5587021440 (.node 5080355280 (.leaf 5054924160) (.leaf 5354228880)) (.node 5748185520 (.leaf 5742216480) (.leaf 5768082320))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4202518320 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2725042320 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6569923360 (.node 6085862640 (.node 5966840880 (.node 5907111210 (.leaf 5904465840) .empty) (.leaf 5984138160)) (.node 6459993540 (.leaf 6130204080) (.leaf 6544057520))) (.node 7004939760 (.node 6684472080 (.node 6595789200 (.leaf 6571913040) .empty) (.leaf 6750984240)) (.node 7177770600 (.leaf 7061374320) (.leaf 7216569360))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8063087760 (.node 7565758200 (.node 7435668240 (.node 7395640560 (.leaf 7371764400) .empty) (.leaf 7507560060)) (.node 7785617840 (.leaf 7682154480) (.leaf 8014715280))) (.node 8225337120 (.node 8183553840 (.leaf 8105413680) (.leaf 8199471280)) (.node 8339451120 (.leaf 8314020000) (.leaf 8380532160))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7283081520 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9344958480 (.node 9078909840 (.node 9007281360 (.node 9001312320 (.leaf 8846117280) .empty) (.leaf 9027178160)) (.node 9166207050 (.leaf 9163561680) (.leaf 9225936720))) (.node 9854885040 (.node 9829019200 (.leaf 9719089380) (.leaf 9831008880)) (.node 10010080080 (.leaf 9943567920) (.leaf 10048878840))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10694764080 (.node 10475665200 (.node 10359268920 (.node 10320470160 (.leaf 10264035600) .empty) (.leaf 10436866440)) (.node 10630860240 (.leaf 10542177360) (.leaf 10654736400))) (.node 10990259280 (.node 10824854040 (.leaf 10766655900) (.leaf 10941250320)) (.node 11322183600 (.leaf 11273811120) (.leaf 11458567120))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10165275120 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8613324720 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5819814000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 12286274000 (.node 12105213120 (.node 11639628000 (.node 11598546960 (.leaf 11573115840) .empty) (.leaf 11872420560)) (.node 12260408160 (.leaf 12171725280) (.leaf 12266377200))) (.node 12919987080 (.node 12425302890 (.node 12422657520 (.leaf 12338005680) .empty) (.leaf 12604054320)) (.node 13050077040 (.leaf 12978185220) (.leaf 13088115040))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 13695962280 (.node 13424370960 (.node 13269175920 (.node 13202663760 (.leaf 13113980880) .empty) (.leaf 13307974680)) (.node 13523131440 (.leaf 13480805520) (.leaf 13579566000))) (.node 13913832240 (.node 13801273200 (.leaf 13734761040) (.leaf 13889956080)) (.node 14025751740 (.leaf 13953859920) (.leaf 14083949880))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 13090104720 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 15131516400 (.node 14737559760 (.node 14581279440 (.node 14578634070 (.leaf 14399882640) .empty) (.leaf 14717662960)) (.node 14832211680 (.leaf 14743528800) (.leaf 14898723840))) (.node 30728617920 (.node 30651020400 (.leaf 30321230940) (.leaf 30695361840)) (.node 30834432720 (.leaf 30797086320) (.leaf 30876758640))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 31840849040 (.node 31293971280 (.node 31083932880 (.node 31039008000 (.leaf 31033038960) .empty) (.leaf 31194203040)) (.node 31426995600 (.leaf 31368797460) (.leaf 31726300320))) (.node 32025605040 (.node 31892580720 (.leaf 31856766480) (.leaf 31934906640)) (.node 32358165840 (.leaf 32324909760) (.leaf 32474562120))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 30961410480 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 14249355120 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 33152399280 (.node 32862549720 (.node 32680494000 (.node 32668555920 (.leaf 32624214480) .empty) (.leaf 32823750960)) (.node 33035380560 (.leaf 33027444450) (.leaf 33082409360))) (.node 33580326780 (.node 33496262800 (.leaf 33355848240) (.leaf 33522128640)) (.node 33954457680 (.leaf 33910116240) (.leaf 33987713760))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 34553067120 (.node 34298103840 (.node 34220506320 (.node 34135854480 (.leaf 34093528560) .empty) (.leaf 34292134800)) (.node 34343028720 (.leaf 34323969680) (.leaf 34453298880))) (.node 35115862320 (.node 34686091440 (.leaf 34627893300) (.leaf 35099944880)) (.node 35194002480 (.leaf 35151676560) (.leaf 35284700880))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 34056182160 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 36107351280 (.node 35883310320 (.node 35733657960 (.node 35617261680 (.leaf 35584005600) .empty) (.leaf 35772456720)) (.node 35939589840 (.leaf 35927651760) (.leaf 36082846800))) (.node 36341505200 (.node 36286540290 (.leaf 36121645560) (.leaf 36294476400)) (.node 36614944080 (.leaf 36411495120) (.leaf 36755358640))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 37551230640 (.node 37213553520 (.node 37014017040 (.node 36839422620 (.leaf 36781224480) .empty) (.leaf 37169212080)) (.node 37352624400 (.leaf 37246809600) (.leaf 37479602160))) (.node 37812162960 (.node 37583065520 (.leaf 37557199680) (.leaf 37712394720)) (.node 37945187280 (.leaf 37886989140) (.leaf 38359040720))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 36763317360 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 35507712240 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 32513360880 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11484432960 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 38992753800 (.node 38543796720 (.node 38439871470 (.node 38410772400 (.leaf 38384906560) .empty) (.leaf 38453098320)) (.node 38843101440 (.leaf 38766808080) (.leaf 38876357520))) (.node 39341942640 (.node 39186747600 (.node 39142406160 (.leaf 39031552560) .empty) (.leaf 39198685680)) (.node 39441710880 (.leaf 39366447120) (.leaf 39511246320))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 40273112880 (.node 40014454480 (.node 39670590960 (.node 39600601040 (.leaf 39553572240) .empty) (.leaf 39874039920)) (.node 40040320320 (.leaf 40022413200) (.leaf 40098518460))) (.node 40611720240 (.node 40472649360 (.leaf 40428307920) (.leaf 40505905440)) (.node 40816295520 (.leaf 40738698000) (.leaf 40842161360))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 39545636130 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 41698967310 (.node 41204283120 (.node 41130769680 (.node 41122121040 (.leaf 41071258800) .empty) (.leaf 41146084980)) (.node 41644002400 (.leaf 41634054000) (.leaf 41669868240))) (.node 42025903920 (.node 41863862040 (.leaf 41712194160) (.leaf 41980258320)) (.node 42135453360 (.leaf 42102197280) (.leaf 42251849640))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 43273550320 (.node 42700806720 (.node 42457781520 (.node 42445843440 (.leaf 42401502000) .empty) (.leaf 42601038480)) (.node 42812668080 (.leaf 42770342160) (.leaf 43133135760))) (.node 43532208720 (.node 43299416160 (.leaf 43281509040) (.leaf 43357614300)) (.node 43731745200 (.leaf 43687403760) (.leaf 43765001280))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 42290648400 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 40971490560 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 44463378960 (.node 44330354640 (.node 44101257200 (.node 44075391360 (.leaf 43997793840) .empty) (.leaf 44105236560)) (.node 44389865520 (.leaf 44381216880) (.leaf 44405180820))) (.node 44971290000 (.node 44928964080 (.node 44903098240 (.leaf 44893149840) .empty) (.leaf 44958063150)) (.node 45239354160 (.leaf 45122957880) (.leaf 45284999760))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 46029438000 (.node 45704939280 (.node 45549744240 (.node 45510945480 (.leaf 45394549200) .empty) (.leaf 45660597840)) (.node 45860134320 (.leaf 45716877360) (.leaf 45959902560))) (.node 46540604880 (.node 46259207280 (.leaf 46154188080) (.leaf 46532646160)) (.node 46616710140 (.leaf 46558512000) (.leaf 46736529840))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 45361293120 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 47589450480 (.node 47256889680 (.node 47024097120 (.node 46990841040 (.leaf 46946499600) .empty) (.leaf 47129911920)) (.node 47360353040 (.leaf 47334487200) (.leaf 47364332400))) (.node 48217158990 (.node 47664276660 (.leaf 47640312720) (.leaf 48188059920)) (.node 48343254960 (.leaf 48230385840) (.leaf 48382053720))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 49218998400 (.node 48964035120 (.node 48770041320 (.node 48653645040 (.leaf 48537248760) .empty) (.leaf 48919693680)) (.node 48989900960 (.leaf 48975973200) (.leaf 49119230160))) (.node 49791742000 (.node 49413283920 (.leaf 49288533840) (.leaf 49518303120)) (.node 49817607840 (.leaf 49799700720) (.leaf 49995625680))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 48498450000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 46791304560 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 43870816080 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 50623428240 (.node 50389007760 (.node 50283192960 (.node 50249936880 (.leaf 50205595440) .empty) (.leaf 50370490170)) (.node 50593583040 (.leaf 50515985520) (.leaf 50619448880))) (.node 51447155760 (.node 50923372500 (.node 50899408560 (.leaf 50848546320) .empty) (.leaf 51177606480)) (.node 51489481680 (.leaf 51476254830) (.leaf 51602350800))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 52478094240 (.node 52223130960 (.node 52029137160 (.node 51912740880 (.leaf 51757545840) .empty) (.leaf 52178789520)) (.node 52248996800 (.leaf 52235069040) (.leaf 52350938640))) (.node 53058796560 (.node 52777398960 (.leaf 52547629680) (.leaf 53050837840)) (.node 53254721520 (.leaf 53076703680) (.leaf 53309496240))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 51641149560 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 54182468340 (.node 53852678880 (.node 53629586010 (.node 53542288800 (.leaf 53509032720) .empty) (.leaf 53648103600)) (.node 53882524080 (.leaf 53878544720) (.leaf 54107642160))) (.node 54861446640 (.node 54436702320 (.leaf 54292398160) (.leaf 54706251600)) (.node 55016641680 (.leaf 54900245400) (.leaf 55171836720))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 55947811920 (.node 55533958480 (.node 55482226800 (.node 55304861040 (.leaf 55288233000) .empty) (.leaf 55508092640)) (.node 55737190080 (.leaf 55610034480) (.leaf 55806725520))) (.node 56309933680 (.node 56103006960 (.leaf 56036494800) (.leaf 56201024880)) (.node 56335799520 (.leaf 56317892400) (.leaf 56513817360))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 55230034860 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 53464691280 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 57366738000 (.node 56888681850 (.node 56801384640 (.node 56768128560 (.leaf 56723787120) .empty) (.leaf 56864873520)) (.node 57137640560 (.leaf 56907199440) (.leaf 57141619920))) (.node 57771353640 (.node 57499762320 (.leaf 57441564180) (.leaf 57551494000)) (.node 58081743720 (.leaf 57965347440) (.leaf 58120542480))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 58869130320 (.node 58563956880 (.node 58489130700 (.node 58430932560 (.leaf 58275737520) .empty) (.leaf 58547328840)) (.node 58789074960 (.leaf 58741322640) (.leaf 58793054320))) (.node 59295590640 (.node 59065821360 (.leaf 58996285920) (.leaf 59206907760)) (.node 59460120720 (.leaf 59362102800) (.leaf 59569029520))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 58159341240 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 60396736400 (.node 60060480480 (.node 59894200080 (.node 59827687920 (.leaf 59594895360) .empty) (.leaf 59982882960)) (.node 60147777690 (.leaf 60123969360) (.leaf 60166295280))) (.node 60700660020 (.node 60625833840 (.leaf 60400715760) (.leaf 60642461880)) (.node 60810589840 (.leaf 60758858160) (.leaf 61030449480))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 62052150160 (.node 61748226540 (.node 61418437080 (.node 61379638320 (.leaf 61224443280) .empty) (.leaf 61690028400)) (.node 61823052720 (.leaf 61806424680) (.leaf 62048170800))) (.node 62466003600 (.node 62301108870 (.leaf 62128226160) (.leaf 62324917200)) (.node 62621198640 (.leaf 62554686480) (.leaf 62853991200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 61069248240 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 59576988240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 56568592080 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 50050400400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 38374958160 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 41 7 18778599840) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (41 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 44075391360 =
      [0, 0, 775975200, 5975009040, 10630860240, 14898723840, 18002624640, 20330550240, 20563342800, 22115293200, 22968865920, 25219194000, 43997793840, 43997793840, 49740010320, 58663725120, 64405941600, 81554993520, 83960516640, 88849160400, 89237148000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 41 7 44075391360 = 18778599840 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 41 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 41 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 41 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 41 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 41 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 41 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 41 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 41 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 41 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 41 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 41 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 41 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 41 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 41 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 41 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 41 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 41 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 41 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 41 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 41 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 41 7 20 phases = true := by
  decide +kernel

theorem exactSample_41_7 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((18778599840 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 41 7 (by decide) 18778599840 44075391360 phases ?_ phasesBound witnessGap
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
