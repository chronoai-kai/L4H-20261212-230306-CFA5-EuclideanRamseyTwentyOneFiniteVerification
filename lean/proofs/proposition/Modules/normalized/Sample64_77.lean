import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1474352880 (.node 931170240 (.node 424504080 (.node 304421040 (.leaf 155195040) .empty) (.leaf 532097280)) (.node 1097450640 (.leaf 1008767760) (.leaf 1218737520))) (.node 1862340480 (.node 1577816240 (.leaf 1551950400) (.leaf 1772804880)) (.node 2012970960 (.leaf 2010481200) (.leaf 2194901280))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3618866160 (.node 3181498320 (.node 2814673680 (.node 2793510720 (.leaf 2327925600) .empty) (.leaf 2948705760)) (.node 3259095840 (.leaf 3241188720) (.leaf 3325608000))) (.node 4319595280 (.node 4190266080 (.leaf 3724680960) (.leaf 4216131920)) (.node 4423058640 (.leaf 4345461120) (.leaf 4447563120))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2228157360 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5742216480 (.node 5354228880 (.node 4888643760 (.node 4709572560 (.leaf 4655851200) .empty) (.leaf 5121436320)) (.node 5587021440 (.leaf 5553765360) (.leaf 5690484800))) (.node 6177956400 (.node 6052606560 (.leaf 5989117680) (.leaf 6119118720)) (.node 6684472080 (.leaf 6518191680) (.leaf 6793310160))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7804676880 (.node 7249825440 (.node 7138971840 (.leaf 7061374320) (.leaf 7164837680)) (.node 7597502640 (.leaf 7449361920) (.leaf 7646340240))) (.node 8394225840 (.node 7914947040 (.leaf 7815178800) (.leaf 8380532160)) (.node 8432263840 (.leaf 8401695120) (.leaf 8535727200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6983776800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4456314720 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9982692720 (.node 9699690000 (.node 9188459280 (.node 8945885520 (.leaf 8828210160) .empty) (.leaf 9234104880)) (.node 9803153360 (.leaf 9777287520) (.leaf 9906616720))) (.node 10708457760 (.node 10296594000 (.leaf 10043336160) (.leaf 10475665200)) (.node 10776926160 (.leaf 10771946640) (.leaf 10941250320))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12544932400 (.node 11764977840 (.node 11406835440 (.node 11329237920 (.leaf 11225774560) .empty) (.leaf 11576139120)) (.node 12288996720 (.leaf 12271493520) (.leaf 12380331600))) (.node 13113980880 (.node 12648395760 (.leaf 12570798240) (.leaf 12836846880)) (.node 13402200240 (.leaf 13233361680) (.leaf 13501968480))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11174042880 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 29099070000 (.node 28400692320 (.node 28167899760 (.node 27971863920 (.leaf 27968363280) .empty) (.leaf 28304836560)) (.node 28633484880 (.leaf 28533716640) (.leaf 28866277440))) (.node 29564655120 (.node 29202533360 (.leaf 29176667520) (.leaf 29331862560)) (.node 29903262480 (.leaf 29797447680) (.leaf 30229776720))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 31328977680 (.node 30707454960 (.node 30567453840 (.leaf 30521691200) (.leaf 30573422880)) (.node 31194203040 (.leaf 30806215440) (.leaf 31327227360))) (.node 31944312400 (.node 31749323760 (.leaf 31659788160) (.leaf 31840849040)) (.node 32047775760 (.leaf 31970178240) (.leaf 32125373280))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 30418227840 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13967553600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8768519760 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 33881898960 (.node 33217707600 (.node 33077706480 (.node 32978946000 (.leaf 32590958400) .empty) (.leaf 33211738560)) (.node 33366933600 (.leaf 33263470240) (.leaf 33555384720))) (.node 34453298880 (.node 34120738080 (.leaf 33987713760) (.leaf 34220506320)) (.node 34608493920 (.leaf 34582628080) (.leaf 34686091440))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 36056980960 (.node 35490283920 (.node 35384469120 (.node 35251444800 (.leaf 35151676560) .empty) (.leaf 35480324880)) (.node 35816798160 (.leaf 35813297520) (.leaf 36005249280))) (.node 36315639360 (.node 36160444320 (.leaf 36154475280) (.leaf 36274558320)) (.node 36781224480 (.leaf 36382151520) (.leaf 36858822000))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 34918884000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 38177979840 (.node 37622859120 (.node 37402004640 (.node 37324407120 (.leaf 37068791760) .empty) (.leaf 37427870480)) (.node 37860535440 (.leaf 37712394720) (.leaf 38044955520))) (.node 38798760000 (.node 38643564960 (.leaf 38565967440) (.leaf 38664727920)) (.node 39091242960 (.leaf 39031552560) (.leaf 39109150080))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 40505905440 (.node 40040320320 (.node 39468920400 (.leaf 39175662240) (.leaf 39574735200)) (.node 40195515360 (.leaf 40169649520) (.leaf 40273112880))) (.node 41204283120 (.node 40738698000 (.leaf 40559626800) (.leaf 40971490560)) (.node 41437075680 (.leaf 41403819600) (.leaf 41540539040))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 39170411280 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 36947504880 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 43014891920 (.node 42643364400 (.node 42028010640 (.node 41969172960 (.leaf 41902660800) .empty) (.leaf 42534526320)) (.node 42911428560 (.leaf 42833831040) (.leaf 42989026080))) (.node 43447556880 (.node 43209880560 (.leaf 43099879680) (.leaf 43299416160)) (.node 43654731120 (.leaf 43450046640) (.leaf 43665233040))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 44696171520 (.node 44334049760 (.node 44244280080 (.leaf 44230586400) (.leaf 44251749360)) (.node 44618574000 (.leaf 44385781440) (.leaf 44678264400))) (.node 45549744240 (.node 44795939760 (.leaf 44762683680) (.leaf 45038513520)) (.node 45653207600 (.leaf 45627341760) (.leaf 45756670960))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 43765001280 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 47011844880 (.node 46558512000 (.node 46146648240 (.node 45893390400 (.leaf 45860134320) .empty) (.leaf 46325719440)) (.node 46791304560 (.leaf 46622000880) (.leaf 46990841040))) (.node 47256889680 (.node 47075828800 (.leaf 47024097120) (.leaf 47179292160)) (.node 47615032080 (.leaf 47426193360) (.leaf 48121547760))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 49252254480 (.node 48686901120 (.node 48420852480 (.leaf 48394986640) (.leaf 48498450000)) (.node 49034578320 (.leaf 48964035120) (.leaf 49083415920))) (.node 50551799760 (.node 49817607840 (.leaf 49352022720) (.leaf 50382961200)) (.node 51136765680 (.leaf 50671180560) (.leaf 51214363200))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 48230385840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 45832746960 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 41592270720 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 32457934080 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 52843911120 (.node 52209022320 (.node 51513667920 (.node 51496164720 (.leaf 51404829840) .empty) (.leaf 52020183600)) (.node 52378326000 (.leaf 52214001840) (.leaf 52611118560))) (.node 53309496240 (.node 53013214800 (.leaf 53008235280) (.leaf 53076703680)) (.node 53741825280 (.leaf 53488567440) (.leaf 53802468720))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 55249434240 (.node 54596702160 (.node 54085471440 (.node 54007873920 (.leaf 53982008080) .empty) (.leaf 54551056560)) (.node 54839275920 (.leaf 54670437360) (.leaf 54853278480))) (.node 55969982640 (.node 55404629280 (.leaf 55352897600) (.leaf 55870214400)) (.node 56187658800 (.leaf 56138821200) (.leaf 56535336000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 53878544720 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 57965347440 (.node 57607205040 (.node 56991851280 (.node 56827250480 (.leaf 56801384640) .empty) (.leaf 57100689360)) (.node 57732554880 (.leaf 57666042720) (.leaf 57796043760))) (.node 58231396080 (.node 58094676640 (.leaf 58042944960) (.leaf 58198140000)) (.node 58663725120 (.leaf 58430932560) (.leaf 58896517680))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 59594895360 (.node 59362102800 (.node 59328846720 (.leaf 59129310240) (.leaf 59337598320)) (.node 59465566160 (.leaf 59439700320) (.leaf 59569029520))) (.node 60543972720 (.node 60459553440 (.leaf 60166295280) (.leaf 60526065600)) (.node 60836455680 (.leaf 60603663120) (.leaf 60888187360))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 59075588880 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 56723787120 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 62207345200 (.node 61772190480 (.node 61457235840 (.node 60991650720 (.leaf 60977957040) .empty) (.leaf 61557004080)) (.node 61922820960 (.leaf 61774680240) (.leaf 62012356560))) (.node 62566423920 (.node 62310808560 (.leaf 62233211040) (.leaf 62388406080)) (.node 62687710800 (.leaf 62578872720) (.leaf 62694712080))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 64017954000 (.node 63480740400 (.node 63319576320 (.node 63253064160 (.leaf 62853991200) .empty) (.leaf 63360657360)) (.node 63785161440 (.leaf 63629966400) (.leaf 63818417520))) (.node 64716331680 (.node 64383770880 (.leaf 64250746560) (.leaf 64483539120)) (.node 65026721760 (.leaf 64949124240) (.leaf 65052587600))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 62776393680 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 66557509200 (.node 66130994160 (.node 66079830960 (.node 66046574880 (.leaf 65753316720) .empty) (.leaf 66113087040)) (.node 66371745440 (.leaf 66268282080) (.leaf 66423477120))) (.node 67179031920 (.node 67044257280 (.leaf 66656269680) (.leaf 67177281600)) (.node 67599378000 (.leaf 67509842400) (.leaf 67690903280))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 68829000240 (.node 68274732240 (.node 67897830000 (.leaf 67820232480) (.leaf 67975427520)) (.node 68363415120 (.leaf 68307988320) (.leaf 68441012640))) (.node 69216987840 (.node 69067761840 (.leaf 69061792800) (.leaf 69165256160)) (.node 69731953200 (.leaf 69405438960) (.leaf 69741912240))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 67794366640 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 65647501920 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 60970487760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 71101499040 (.node 70458548160 (.node 70303353120 (.node 70070560560 (.leaf 69970792320) .empty) (.leaf 70432682320)) (.node 70768938240 (.leaf 70536145680) (.leaf 71001730800))) (.node 71666852400 (.node 71330379120 (.leaf 71234523360) (.leaf 71340338160)) (.node 71907035200 (.leaf 71855303520) (.leaf 72004529520))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 73381388080 (.node 73096863840 (.node 72708876240 (.node 72631278720 (.leaf 72124612560) .empty) (.leaf 72797559120)) (.node 73252058880 (.leaf 73174461360) (.leaf 73277924720))) (.node 73895009760 (.node 73562448960 (.leaf 73472913360) (.leaf 73710589680)) (.node 74416021680 (.leaf 74028034080) (.leaf 74514782160))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 72010498560 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 76355959680 (.node 75424789440 (.node 75025716480 (.node 75020465520 (.leaf 74941297200) .empty) (.leaf 75318974640)) (.node 76045569600 (.leaf 76019703760) (.leaf 76123167120))) (.node 76821544800 (.node 76588752240 (.leaf 76409681040) (.leaf 76688520480)) (.node 77253873840 (.leaf 77054337360) (.leaf 77287129920))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 78493418640 (.node 78218300160 (.node 77752715040 (.leaf 77591550960) (.leaf 77819227200)) (.node 78377579280 (.leaf 78295897680) (.leaf 78384580560))) (.node 78839080320 (.node 78683885280 (.leaf 78505867440) (.leaf 78761482800)) (.node 78949933920 (.leaf 78864946160) (.leaf 79059934800))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 77442324960 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 74648814240 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 80235835680 (.node 80080640640 (.node 79515287280 (.node 79300100880 (.leaf 79297611120) .empty) (.leaf 79615055520)) (.node 80101803600 (.leaf 80094334320) (.leaf 80184104000))) (.node 80612737920 (.node 80528318640 (.leaf 80468628240) (.leaf 80546225760)) (.node 81011810880 (.leaf 80888567760) (.leaf 81477396000))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 82408566240 (.node 81743444640 (.node 81632591040 (.leaf 81606725200) (.leaf 81710188560)) (.node 81996702480 (.leaf 81942981120) (.leaf 82175773680))) (.node 82874151360 (.node 82840895280 (.leaf 82641358800) (.leaf 82861899120)) (.node 83029346400 (.leaf 82925883040) (.leaf 83106943920))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 81503261840 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 84933470160 (.node 84270906720 (.node 84080440080 (.node 83971602000 (.leaf 83465086320) .empty) (.leaf 84245040880)) (.node 84536955360 (.leaf 84348504240) (.leaf 84884632560))) (.node 85719393760 (.node 85202076960 (.leaf 85102308720) (.leaf 85667662080)) (.node 86219012880 (.leaf 85822857120) (.leaf 86233015440))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 87363722160 (.node 87090283280 (.node 86986819920 (.leaf 86521234800) (.leaf 87064417440)) (.node 87269822640 (.leaf 87254884080) (.leaf 87330466080))) (.node 88059076560 (.node 87870237840 (.leaf 87762795120) (.leaf 87995587680)) (.node 88228380240 (.leaf 88064056080) (.leaf 88461172800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 86401854000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 83276247600 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 79149470400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 69837768000 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 51240229040 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 64 77 34087482000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (64 * maximumGapScale : ℕ) 21
      (77 * (maximumGapScale / 10) : ℕ) 6119118720 =
      [0, 7981459200, 19853879760, 27136961280, 41636612160, 46724792400, 62920503360, 65048892480, 79182726480, 80878786560, 83140200000, 117227682000, 117227682000, 118291876560, 121750508880, 124943092560, 125707982400, 131860357200, 135684806400, 144730460160, 147557226960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 64 77 6119118720 = 34087482000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 64 77 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 64 77 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 64 77 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 64 77 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 64 77 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 64 77 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 64 77 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 64 77 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 64 77 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 64 77 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 64 77 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 64 77 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 64 77 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 64 77 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 64 77 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 64 77 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 64 77 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 64 77 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 64 77 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 64 77 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 64 77 20 phases = true := by
  decide +kernel

theorem exactSample_64_77 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((77 : ℕ) : ℝ)/10) =
      ((34087482000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 64 77 (by decide) 34087482000 6119118720 phases ?_ phasesBound witnessGap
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
