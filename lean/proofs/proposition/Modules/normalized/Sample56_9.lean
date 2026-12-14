import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1396755360 (.node 775975200 (.node 465585120 (.leaf 304421040) (.leaf 656051760)) (.node 1359998640 (.leaf 931170240) (.leaf 1370889520))) (.node 1862340480 (.node 1629547920 (.leaf 1551950400) (.leaf 1733011280)) (.node 2012970960 (.leaf 1951876080) (.leaf 2327925600))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3491888400 (.node 3026303280 (.node 2793510720 (.leaf 2725042320) (.leaf 2847232080)) (.node 3336693360 (.leaf 3259095840) (.leaf 3407236560))) (.node 3957473520 (.node 3647083440 (.leaf 3599331120) (.leaf 3724680960)) (.node 4035071040 (.leaf 4030986960) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2687695920 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5491165680 (.node 4888643760 (.node 4604119520 (.leaf 4494687120) (.leaf 4655851200)) (.node 5121436320 (.leaf 4966241280) (.leaf 5354228880))) (.node 5819814000 (.node 5587021440 (.leaf 5561155600) (.leaf 5742216480)) (.node 6052606560 (.leaf 5923277360) (.leaf 6142142160))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7597502640 (.node 6983776800 (.node 6750984240 (.leaf 6518191680) (.leaf 6877962000)) (.node 7449361920 (.leaf 7216569360) (.leaf 7475227760))) (.node 7914947040 (.node 7789597200 (.leaf 7682154480) (.leaf 7837349520)) (.node 8221253040 (.leaf 8147739600) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6203237040 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4126777200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9389299920 (.node 8794385600 (.node 8458129680 (.leaf 8317043280) (.leaf 8684953200)) (.node 9078909840 (.leaf 8846117280) (.leaf 9156507360))) (.node 9777287520 (.node 9681431760 (.leaf 9544494960) (.leaf 9751421680)) (.node 10010080080 (.leaf 9932482560) (.leaf 10113543440))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11174042880 (.node 10708457760 (.node 10348687440 (.leaf 10332408240) (.leaf 10393503120)) (.node 10941250320 (.leaf 10892241360) (.leaf 11068228080))) (.node 11787768720 (.node 11639628000 (.leaf 11406835440) (.leaf 11665493840)) (.node 11872420560 (.leaf 11846554720) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10242872640 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13036383360 (.node 12507309360 (.node 12338005680 (.leaf 12027615600) (.leaf 12415603200)) (.node 12875219280 (.leaf 12648395760) (.leaf 12984651680))) (.node 13627318320 (.node 13269175920 (.leaf 13159626480) (.leaf 13579566000)) (.node 13871697840 (.leaf 13734761040) (.leaf 13941687760))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15131516400 (.node 14522674320 (.node 14200346160 (.leaf 14122748640) (.leaf 14433138720)) (.node 14898723840 (.leaf 14538953520) (.leaf 15082507440))) (.node 15674699040 (.node 15364308960 (.leaf 15258494160) (.leaf 15597101520)) (.node 15855759920 (.leaf 15829894080) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13967553600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11979863280 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8225337120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16838661840 (.node 16217881680 (.node 16062686640 (.leaf 16036820800) (.leaf 16170129360)) (.node 16605869280 (.leaf 16528271760) (.leaf 16761064320))) (.node 17381844480 (.node 17226649440 (.leaf 17149051920) (.leaf 17349892560)) (.node 17753495760 (.leaf 17459442000) (.leaf 17769832080))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18712940400 (.node 18157819680 (.node 18061963920 (.leaf 17925027120) (.leaf 18131953840)) (.node 18390612240 (.leaf 18313014720) (.leaf 18623404800))) (.node 19448760240 (.node 19088989920 (.leaf 18729219600) (.leaf 19321782480)) (.node 19864965120 (.leaf 19554575040) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17817584400 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20796135360 (.node 20252952720 (.node 20168300880 (.leaf 20046026000) (.leaf 20227086880)) (.node 20408147760 (.leaf 20360395440) (.leaf 20718537840))) (.node 21540158640 (.node 21028927920 (.leaf 20828087280) (.leaf 21339318000)) (.node 21649708080 (.leaf 21572110560) (.leaf 21943761840))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 22813670880 (.node 22322219920 (.node 22115293200 (.leaf 22007850480) (.leaf 22199945040)) (.node 22503280800 (.leaf 22348085760) (.leaf 22580878320))) (.node 23279256000 (.node 22919485680 (.leaf 22903206480) (.leaf 23046463440)) (.node 46713707040 (.leaf 46622000880) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 21960098160 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20020160160 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 47901546000 (.node 47341541520 (.node 47101694640 (.leaf 47024097120) (.leaf 47256889680)) (.node 47489682240 (.leaf 47412084720) (.leaf 47722474800))) (.node 48061082160 (.node 48023735760 (.leaf 47955267360) (.leaf 48058730720)) (.node 48653645040 (.leaf 48420852480) (.leaf 48735807120))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 49817607840 (.node 49196827680 (.node 49015766800 (.leaf 48886437600) (.leaf 49119230160)) (.node 49377888560 (.leaf 49352022720) (.leaf 49388779440))) (.node 50444357040 (.node 50092726320 (.leaf 49972802880) (.leaf 50283192960)) (.node 50812266960 (.leaf 50748778080) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 48796902000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 51602350800 (.node 51291960720 (.node 50981570640 (.leaf 50929838960) (.leaf 51214363200)) (.node 51501930480 (.leaf 51447155760) (.leaf 51531807600))) (.node 52091812080 (.node 51912740880 (.leaf 51679948320) (.leaf 52059767760)) (.node 52214001840 (.leaf 52145533440) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 53542288800 (.node 53076703680 (.node 52843911120 (.leaf 52611118560) (.leaf 52987168080)) (.node 53309496240 (.leaf 53206032880) (.leaf 53387093760))) (.node 54163068960 (.node 53739267120 (.leaf 53568154640) (.leaf 54007873920)) (.node 54473459040 (.leaf 54282992400) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 52248996800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 50903973120 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 46791304560 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15978034800 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 55637421840 (.node 55171836720 (.node 55002533040 (.leaf 54939044160) (.leaf 55120105040)) (.node 55404629280 (.leaf 55301165920) (.leaf 55482226800))) (.node 55870214400 (.node 55722073680 (.leaf 55692196560) (.leaf 55792616880)) (.node 56250033840 (.leaf 56103006960) (.leaf 56282078160))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 57577359840 (.node 57034177200 (.node 56439262880 (.leaf 56404267920) (.leaf 56801384640)) (.node 57396298960 (.leaf 57266969760) (.leaf 57499762320))) (.node 58198140000 (.node 57753717840 (.leaf 57732554880) (.leaf 57929533200)) (.node 58473258480 (.leaf 58353335040) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 56335799520 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 59491432000 (.node 59170391280 (.node 58921022160 (.leaf 58824889200) (.leaf 59129310240)) (.node 59310371120 (.leaf 59192799120) (.leaf 59362102800))) (.node 59882462640 (.node 59672492880 (.leaf 59594895360) (.leaf 59827687920)) (.node 59982882960 (.leaf 59912339760) (.leaf 60060480480))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 61586565040 (.node 60836455680 (.node 60526065600 (.leaf 60472344240) (.leaf 60603663120)) (.node 61224443280 (.leaf 60991650720) (.leaf 61457235840))) (.node 61943983920 (.node 61767625920 (.leaf 61690028400) (.leaf 61922820960)) (.node 62388406080 (.leaf 62119799280) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 60293273040 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 58663725120 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 63500637200 (.node 63111288240 (.node 62853991200 (.leaf 62663524560) (.leaf 63015155280)) (.node 63360657360 (.leaf 63319576320) (.leaf 63383065200))) (.node 63785161440 (.node 63681698080 (.leaf 63552368880) (.leaf 63767254320)) (.node 64017954000 (.leaf 63862758960) (.leaf 64072728720))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 65647501920 (.node 64716331680 (.node 64483539120 (.leaf 64250746560) (.leaf 64662610320)) (.node 65026721760 (.leaf 64793929200) (.leaf 65414709360))) (.node 65957892000 (.node 65782276560 (.leaf 65776831120) (.leaf 65880294480)) (.node 66134250000 (.leaf 66113087040) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 64173149040 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 67573331280 (.node 66853790640 (.node 66733867200 (.leaf 66578672160) (.leaf 66838852080)) (.node 67509842400 (.leaf 67044257280) (.leaf 67550923440))) (.node 67975427520 (.node 67742634960 (.leaf 67690903280) (.leaf 67957520400)) (.node 68208220080 (.leaf 68053025040) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 69786036320 (.node 68984195280 (.node 68852876400 (.leaf 68673805200) (.leaf 68906597760)) (.node 69294585360 (.leaf 69216987840) (.leaf 69604975440))) (.node 70070560560 (.node 69967097200 (.leaf 69837768000) (.leaf 69972542640)) (.node 70303353120 (.leaf 70148158080) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 68441012640 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 66310065360 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 62543601120 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 71741189520 (.node 71029118160 (.node 70768938240 (.leaf 70500331440) (.leaf 70924133280)) (.node 71234523360 (.leaf 71044056720) (.leaf 71700108480))) (.node 72147786480 (.node 71881169360 (.leaf 71763597360) (.leaf 71932901040)) (.node 72243291120 (.leaf 72165693600) (.leaf 72398486160))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 73795241520 (.node 73096863840 (.node 72864071280 (.leaf 72643530960) (.leaf 73043142480)) (.node 73407253920 (.leaf 73174461360) (.leaf 73484851440))) (.node 74260826640 (.node 74028034080 (.leaf 73976302400) (.leaf 74157363280)) (.node 74507312880 (.leaf 74338424160) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 72631278720 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 76071435440 (.node 75219384240 (.node 74959204320 (.leaf 74690597520) (.leaf 75114399360)) (.node 75424789440 (.leaf 75234322800) (.leaf 75890374560))) (.node 76433557200 (.node 76338052560 (.leaf 76123167120) (.leaf 76355959680)) (.node 76833797040 (.leaf 76821544800) (.leaf 77028471520))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 78451092720 (.node 77985507600 (.node 77597520000 (.leaf 77364727440) (.leaf 77675117520)) (.node 78218300160 (.leaf 78166568480) (.leaf 78347629360))) (.node 79149470400 (.node 78705048240 (.leaf 78697578960) (.leaf 78880863600)) (.node 79409650320 (.leaf 79304665440) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 77054337360 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 74514782160 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 80528318640 (.node 79899579760 (.node 79615055520 (.leaf 79504785360) (.leaf 79847848080)) (.node 80261701520 (.leaf 80080640640) (.leaf 80313433200))) (.node 81011810880 (.node 80623823280 (.leaf 80546225760) (.leaf 80856615840)) (.node 81244603440 (.leaf 81218737600) (.leaf 81456233040))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 82887845040 (.node 82175773680 (.node 81865383600 (.leaf 81787786080) (.leaf 81942981120)) (.node 82537895440 (.leaf 82408566240) (.leaf 82563761280))) (.node 83339736480 (.node 83071129680 (.leaf 82895314320) (.leaf 83106943920)) (.node 83614854960 (.leaf 83494931520) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 81554993520 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 84718584720 (.node 84089845840 (.node 83823228720 (.leaf 83805321600) (.leaf 84038114160)) (.node 84451967600 (.leaf 84270906720) (.leaf 84503699280))) (.node 85409003680 (.node 85046881920 (.leaf 84736491840) (.leaf 85202076960)) (.node 85646499120 (.leaf 85434869520) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 87530002560 (.node 86754027360 (.node 86366039760 (.leaf 86055649680) (.leaf 86676429840)) (.node 87085580400 (.leaf 87078111120) (.leaf 87297210000))) (.node 88228380240 (.node 87995587680 (.leaf 87685197600) (.leaf 88013494800)) (.node 88461172800 (.leaf 88280111920) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 85978052160 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 83695051440 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 79424588880 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 70324516080 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 54634623120 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 56 9 29797447680) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (56 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 23279256000 =
      [0, 0, 3724680960, 3724680960, 11872420560, 11872420560, 41669868240, 41669868240, 45627341760, 45627341760, 70768938240, 70768938240, 75424789440, 75424789440, 79149470400, 91953061200, 91953061200, 104989444560, 104989444560, 125475189840, 125475189840] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 56 9 23279256000 = 29797447680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 56 9 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 56 9 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 56 9 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 56 9 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 56 9 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 56 9 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 56 9 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 56 9 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 56 9 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 56 9 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 56 9 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 56 9 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 56 9 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 56 9 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 56 9 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 56 9 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 56 9 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 56 9 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 56 9 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 56 9 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 56 9 20 phases = true := by
  decide +kernel

theorem exactSample_56_9 :
    ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((29797447680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 56 9 (by decide) 29797447680 23279256000 phases ?_ phasesBound witnessGap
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
