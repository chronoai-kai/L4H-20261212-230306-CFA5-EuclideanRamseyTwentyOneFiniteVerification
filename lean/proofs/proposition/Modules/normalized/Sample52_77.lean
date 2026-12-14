import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 864658080 (.node 232792560 (.node 155195040 (.node 129329200 (.leaf 77597520) .empty) (.leaf 181060880)) (.node 698377680 (.leaf 571399920) (.leaf 725765040))) (.node 1163962800 (.node 972251280 (.leaf 910007280) (.leaf 1047566520)) (.node 1241560320 (.leaf 1218737520) (.leaf 1396755360))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2560718160 (.node 2128389120 (.node 1939938000 (.leaf 1496523600) (.leaf 2095133040)) (.node 2431388960 (.leaf 2327925600) (.leaf 2483120640))) (.node 2871108240 (.node 2760254640 (.leaf 2677114440) (.leaf 2793510720)) (.node 3068629200 (.leaf 3026303280) (.leaf 3259095840))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1465223760 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4578253680 (.node 3802278480 (.node 3569485920 (.node 3467383920 (.leaf 3407236560) .empty) (.leaf 3724680960)) (.node 4023985680 (.leaf 3957473520) (.leaf 4190266080))) (.node 9544494960 (.node 4655851200 (.leaf 4629985360) (.leaf 9511238880)) (.node 10010080080 (.leaf 9838548720) (.leaf 10242872640))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 11484432960 (.node 10941250320 (.node 10708457760 (.leaf 10475665200) (.leaf 10774969920)) (.node 11329237920 (.leaf 11237531760) (.leaf 11380969600))) (.node 11914746480 (.node 11606371920 (.leaf 11576139120) (.leaf 11872420560)) (.node 12215483280 (.leaf 12038700960) (.leaf 12221609400))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 10342640880 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3392120160 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 13631297680 (.node 13501968480 (.node 13269175920 (.node 12870102960 (.leaf 12803590800) .empty) (.leaf 13302432000)) (.node 13579566000 (.leaf 13527834320) (.leaf 13605431840))) (.node 14073368400 (.node 13683029360 (.leaf 13657163520) (.leaf 13734761040)) (.node 14411975760 (.leaf 14200346160) (.leaf 14433138720))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 15364308960 (.node 14898723840 (.node 14665931280 (.leaf 14566163040) (.leaf 14743528800)) (.node 14998492080 (.leaf 14967192240) (.leaf 15213678480))) (.node 15829894080 (.node 15460164720 (.leaf 15441906480) (.leaf 15706650960)) (.node 15985089120 (.leaf 15881625760) (.leaf 16062686640))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 14510736240 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 17226649440 (.node 16761064320 (.node 16295479200 (.node 16262223120 (.leaf 16209713520) .empty) (.leaf 16528271760)) (.node 16916259360 (.leaf 16909205040) (.leaf 17093625120))) (.node 17692234560 (.node 17459442000 (.leaf 17247812400) (.leaf 17525954160)) (.node 18002624640 (.leaf 17808630840) (.leaf 18028490480))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 18623404800 (.node 18183685520 (.node 18131953840 (.leaf 18106088000) (.leaf 18157819680)) (.node 18390612240 (.leaf 18235417200) (.leaf 18586648080))) (.node 19088989920 (.node 18856197360 (.leaf 18789685200) (.leaf 19011392400)) (.node 19406434320 (.leaf 19244184960) (.leaf 19421550720))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 18080222160 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 16179082920 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 12570798240 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 21184122960 (.node 20330550240 (.node 20053416240 (.node 19942562640 (.leaf 19787367600) .empty) (.leaf 20083649040)) (.node 20685281760 (.leaf 20485745280) (.leaf 20718537840))) (.node 21766104360 (.node 21416915520 (.leaf 21317147280) (.leaf 21649708080)) (.node 22087905840 (.leaf 21949012800) (.leaf 22115293200))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 22684341680 (.node 22580878320 (.node 22503280800 (.leaf 22334392080) (.leaf 22529146640)) (.node 22632610000 (.leaf 22606744160) (.leaf 22658475840))) (.node 22919485680 (.node 22813670880 (.leaf 22736073360) (.leaf 22827364560)) (.node 23212743840 (.leaf 23046463440) (.leaf 23395652280))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 22242270960 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 25078107600 (.node 24476474880 (.node 23977633680 (.node 23844609360 (.leaf 23744841120) .empty) (.leaf 24443218800)) (.node 24831206400 (.leaf 24676011360) (.leaf 24957812880))) (.node 25740205920 (.node 25374389040 (.leaf 25108340400) (.leaf 25416714960)) (.node 26072766720 (.leaf 25917571680) (.leaf 26150364240))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 27029802800 (.node 26804400480 (.node 26538351840 (.leaf 26372071440) (.leaf 26771144400)) (.node 26978071120 (.leaf 26926339440) (.leaf 27003936960))) (.node 27159132000 (.node 27081534480 (.leaf 27055668640) (.leaf 27133266160)) (.node 27353125800 (.leaf 27236729520) (.leaf 27469522080))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 26305559280 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 23512048560 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 28400692320 (.node 28068131520 (.node 27935107200 (.node 27913944240 (.leaf 27702314640) .empty) (.leaf 28012704720)) (.node 28245497280 (.leaf 28167899760) (.leaf 28252551600))) (.node 29099070000 (.node 28899533520 (.leaf 28866277440) (.leaf 28952043120)) (.node 29331862560 (.leaf 29208619440) (.leaf 29455105680))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 30495825360 (.node 30163264560 (.node 29797447680 (.leaf 29719850160) (.leaf 29948078160)) (.node 30411173520 (.leaf 30263032800) (.leaf 30418227840))) (.node 30749780880 (.node 30651020400 (.leaf 30595593600) (.leaf 30728617920)) (.node 31027922640 (.leaf 30961410480) (.leaf 31088388240))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29701591920 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 31582190640 (.node 31478727280 (.node 31328977680 (.leaf 31310599320) (.leaf 31426995600)) (.node 31530458960 (.leaf 31504593120) (.leaf 31556324800))) (.node 31892580720 (.node 31659788160 (.leaf 31633922320) (.leaf 31859324640)) (.node 32358165840 (.leaf 32291653680) (.leaf 32590958400))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 33780787040 (.node 33289336080 (.node 33123055680 (.leaf 32940147240) (.leaf 33247010160)) (.node 33585617520 (.leaf 33555384720) (.leaf 33677323680))) (.node 34386786720 (.node 33924224880 (.leaf 33832518720) (.leaf 34220506320)) (.node 34819115760 (.leaf 34686091440) (.leaf 34918884000))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 32746153440 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 31194203040 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 27635802480 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 19745041680 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 36134578480 (.node 36005249280 (.node 35927651760 (.node 35450981280 (.leaf 35323207920) .empty) (.leaf 35979383440)) (.node 36056980960 (.leaf 36031115120) (.leaf 36082846800))) (.node 36548431920 (.node 36329333040 (.leaf 36160444320) (.leaf 36421454160)) (.node 36714712320 (.leaf 36575819280) (.leaf 36822305520))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 37789992240 (.node 37246809600 (.node 37068791760 (.leaf 37014017040) (.leaf 37091614560)) (.node 37479602160 (.leaf 37346577840) (.leaf 37700142480))) (.node 38281443200 (.node 37978443360 (.leaf 37945187280) (.leaf 38177979840)) (.node 38410772400 (.leaf 38333174880) (.leaf 38527168680))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 36897620760 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 39574735200 (.node 39109150080 (.node 38876357520 (.node 38721162480 (.leaf 38643564960) .empty) (.leaf 38918683440)) (.node 39257290800 (.leaf 39242174400) (.leaf 39419540160))) (.node 40040320320 (.node 39807527760 (.leaf 39652332720) (.leaf 39874039920)) (.node 40480039600 (.leaf 40428307920) (.leaf 40505905440))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 41694372720 (.node 41204283120 (.node 40971490560 (.leaf 40583502960) (.leaf 41137770960)) (.node 41437075680 (.leaf 41415912720) (.leaf 41592270720))) (.node 42093127440 (.node 41769636480 (.leaf 41754520080) (.leaf 41902660800)) (.node 42290648400 (.leaf 42135453360) (.leaf 42368245920))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 40531771280 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 38610308880 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 43450046640 (.node 42833831040 (.node 42678636000 (.node 42601038480 (.leaf 42484642200) .empty) (.leaf 42782099360)) (.node 43221818640 (.leaf 43033367520) (.leaf 43299416160))) (.node 43920196320 (.node 43696532880 (.leaf 43665233040) (.leaf 43765001280)) (.node 43997793840 (.leaf 43943019120) (.leaf 44071307280))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 45006561600 (.node 44463378960 (.node 44189505360 (.leaf 44152988880) (.leaf 44251749360)) (.node 44928964080 (.leaf 44590356720) (.leaf 44980695760))) (.node 45361293120 (.node 45084159120 (.leaf 45032427440) (.leaf 45161756640)) (.node 45860134320 (.leaf 45394549200) (.leaf 46092926880))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 44097562080 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 47231023840 (.node 46791304560 (.node 46442115720 (.leaf 46325719440) (.leaf 46625024160)) (.node 47087586000 (.leaf 47024097120) (.leaf 47179292160))) (.node 47722474800 (.node 47426193360 (.leaf 47334487200) (.leaf 47456426160)) (.node 48065537520 (.leaf 47888755200) (.leaf 48071663640))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 49507217760 (.node 49152486240 (.node 48653645040 (.leaf 48420852480) (.leaf 49119230160)) (.node 49429620240 (.leaf 49352022720) (.leaf 49481351920))) (.node 50050400400 (.node 49584815280 (.leaf 49533083600) (.leaf 49923422640)) (.node 50360790480 (.leaf 50262030000) (.leaf 50416217280))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 48321084240 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 46192695120 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 42401502000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 51291960720 (.node 50817246480 (.node 50593583040 (.node 50570760240 (.leaf 50515985520) .empty) (.leaf 50748778080)) (.node 51063732720 (.leaf 50848546320) (.leaf 51214363200))) (.node 51835143360 (.node 51679948320 (.leaf 51310218960) (.leaf 51731680000)) (.node 52029137160 (.leaf 51912740880) (.leaf 52112277360))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 53076703680 (.node 52611118560 (.node 52378326000 (.leaf 52223130960) (.leaf 52420651920)) (.node 52759259280 (.leaf 52744142880) (.leaf 52921508640))) (.node 53542288800 (.node 53309496240 (.leaf 53097866640) (.leaf 53376008400)) (.node 53852678880 (.leaf 53658685080) (.leaf 53878544720))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 52145533440 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 54706251600 (.node 54085471440 (.node 54007873920 (.node 53982008080 (.leaf 53956142240) .empty) (.leaf 54033739760)) (.node 54473459040 (.leaf 54436702320) (.leaf 54639739440))) (.node 55256488560 (.node 54939044160 (.leaf 54861446640) (.leaf 55094239200)) (.node 55404629280 (.leaf 55271604960) (.leaf 55595095920))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 56535336000 (.node 56103006960 (.node 55903470480 (.leaf 55792616880) (.leaf 55933703280)) (.node 56232336160 (.leaf 56180604480) (.leaf 56335799520))) (.node 57167201520 (.node 56813636880 (.leaf 56568592080) (.leaf 57034177200)) (.node 57499762320 (.leaf 57266969760) (.leaf 57616158600))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 55637421840 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 53930276400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 58456798400 (.node 58184446320 (.node 57965347440 (.node 57937960080 (.leaf 57799067040) .empty) (.leaf 58092325200)) (.node 58379200880 (.leaf 58353335040) (.leaf 58430932560))) (.node 58586127600 (.node 58508530080 (.leaf 58482664240) (.leaf 58534395920)) (.node 59129310240 (.leaf 59062798080) (.leaf 59362102800))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 60958394640 (.node 60326529120 (.node 59827687920 (.leaf 59694663600) (.leaf 60293273040)) (.node 60807867120 (.leaf 60681260640) (.leaf 60928161840))) (.node 61573632120 (.node 61266769200 (.leaf 61224443280) (.leaf 61390723680)) (.node 61922820960 (.leaf 61767625920) (.leaf 62000418480))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 59594895360 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 62983320400 (.node 62853991200 (.node 62621198640 (.leaf 62222125680) (.leaf 62654454720)) (.node 62931588720 (.leaf 62879857040) (.leaf 62957454560))) (.node 63184801680 (.node 63035052080 (.leaf 63009186240) (.leaf 63086783760)) (.node 63319576320 (.leaf 63203180040) (.leaf 63425391120))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 64102605840 (.node 63862758960 (.node 63763998480 (.leaf 63552368880) (.leaf 63785161440)) (.node 64017954000 (.leaf 63918185760) (.leaf 64095551520))) (.node 64812187440 (.node 64716331680 (.leaf 64250746560) (.leaf 64749587760)) (.node 65058673680 (.leaf 64949124240) (.leaf 65181916800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 63485856720 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 62155613520 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 57691473840 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 50442472080 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 35151676560 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 52 77 26538351840) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (52 * maximumGapScale : ℕ) 21
      (77 * (maximumGapScale / 10) : ℕ) 22580878320 =
      [0, 0, 3724680960, 3724680960, 4190266080, 4190266080, 4655851200, 13036383360, 13036383360, 39574735200, 39574735200, 44230586400, 44230586400, 53076703680, 53076703680, 66578672160, 66578672160, 80546225760, 80546225760, 107084577600, 107084577600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 52 77 22580878320 = 26538351840 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 52 77 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 52 77 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 52 77 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 52 77 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 52 77 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 52 77 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 52 77 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 52 77 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 52 77 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 52 77 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 52 77 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 52 77 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 52 77 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 52 77 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 52 77 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 52 77 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 52 77 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 52 77 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 52 77 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 52 77 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 52 77 20 phases = true := by
  decide +kernel

theorem exactSample_52_77 :
    ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((77 : ℕ) : ℝ)/10) =
      ((26538351840 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 52 77 (by decide) 26538351840 22580878320 phases ?_ phasesBound witnessGap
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
