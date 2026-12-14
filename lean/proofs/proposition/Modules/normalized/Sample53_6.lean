import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 823727520 (.node 620780160 (.node 332560800 (.node 250699680 (.leaf 116396280) .empty) (.leaf 465585120)) (.node 775975200 (.leaf 698377680) (.leaf 785674890))) (.node 1296987120 (.node 1008767760 (.node 931170240 (.leaf 879438560) .empty) (.leaf 1138096960)) (.node 1481407200 (.leaf 1454953500) (.leaf 1523733120))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3044210400 (.node 2276193920 (.node 2017535520 (.node 1933968960 (.leaf 1729316160) .empty) (.leaf 2261413440)) (.node 2492249760 (.leaf 2327925600) (.leaf 2909907000))) (.node 3414290880 (.node 3136573440 (.leaf 3126071520) (.leaf 3259095840)) (.node 3543620080 (.leaf 3491888400) (.leaf 3569485920))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1571349780 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4364860500 (.node 4248464220 (.node 4090497840 (.node 3802278480 (.leaf 3724680960) .empty) (.leaf 4162878720)) (.node 4317243840 (.leaf 4274917920) (.leaf 4359569760))) (.node 5034139110 (.node 4727479680 (.leaf 4522826880) (.leaf 4811046240)) (.node 5121436320 (.leaf 5054924160) (.leaf 5285760480))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6466460000 (.node 6207801600 (.node 5930084160 (.node 5919582240 (.leaf 5837721120) .empty) (.leaf 6052606560)) (.node 6337130800 (.leaf 6285399120) (.leaf 6362996640))) (.node 6884008560 (.node 6595789200 (.leaf 6518191680) (.leaf 6784240320)) (.node 7068428640 (.leaf 6956389440) (.leaf 7110754560))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5703417720 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3672949280 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7914947040 (.node 7604556960 (.node 7449361920 (.node 7316337600 (.leaf 7158371220) .empty) (.leaf 7520990400)) (.node 7827649830 (.leaf 7748666640) (.leaf 7848434880))) (.node 8846117280 (.node 8631231840 (.node 8613324720 (.leaf 8496928440) .empty) (.leaf 8713092960)) (.node 9078909840 (.leaf 9001312320) (.leaf 9130641520))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9946591200 (.node 9630260640 (.node 9389299920 (.node 9311702400 (.leaf 9259970720) .empty) (.leaf 9577751040)) (.node 9749900160 (.leaf 9741473280) (.leaf 9904265280))) (.node 10314501120 (.node 10109848320 (.leaf 9951881940) (.leaf 10242872640)) (.node 10542177360 (.leaf 10398067680) (.leaf 10621160550))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9156507360 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11872420560 (.node 11506603680 (.node 11420529120 (.node 11406835440 (.leaf 11290439160) .empty) (.leaf 11424742560)) (.node 11639628000 (.leaf 11536164640) (.leaf 11794823040))) (.node 12182810640 (.node 12053481440 (.leaf 11950018080) (.leaf 12105213120)) (.node 12371261760 (.leaf 12299206920) (.leaf 12423771360))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13414671270 (.node 12903359040 (.node 12740101920 (.node 12697776000 (.leaf 12543410880) .empty) (.leaf 12745392660)) (.node 13191578400 (.leaf 13036383360) (.leaf 13335688080))) (.node 14218253280 (.node 14200346160 (.leaf 14083949880) (.leaf 14214039840)) (.node 14329675360 (.leaf 14300114400) (.leaf 14433138720))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12534984000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10708457760 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7153080480 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15533612640 (.node 15164772480 (.node 14898723840 (.node 14846992160 (.leaf 14665931280) .empty) (.leaf 15092717640)) (.node 15328494720 (.leaf 15247912680) (.leaf 15491286720))) (.node 15985089120 (.node 15696869760 (.node 15575938560 (.leaf 15538903380) .empty) (.leaf 15829894080)) (.node 16129198800 (.leaf 16123947840) (.leaf 16208181990))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17381844480 (.node 17093625120 (.node 17007550560 (.node 16993856880 (.leaf 16877460600) .empty) (.leaf 17011764000)) (.node 17226649440 (.leaf 17123186080) (.leaf 17252515280))) (.node 17958283200 (.node 17692234560 (.leaf 17459442000) (.leaf 17886228360)) (.node 18284797440 (.leaf 18122005440) (.leaf 18327123360))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16561527840 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19670971320 (.node 18917458560 (.node 18678179520 (.node 18623404800 (.leaf 18369449280) .empty) (.leaf 18778599840)) (.node 19232246880 (.leaf 18922709520) (.leaf 19355038560))) (.node 19887135840 (.node 19801061280 (.leaf 19787367600) (.leaf 19805274720)) (.node 20020160160 (.leaf 19916696800) (.leaf 20046026000))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 21416915520 (.node 20915516160 (.node 20679739080 (.node 20456646210 (.leaf 20252952720) .empty) (.leaf 20751793920)) (.node 21125924820 (.leaf 21120634080) (.leaf 21162960000))) (.node 22025757600 (.node 21572110560 (.leaf 21471690240) (.leaf 21716220240)) (.node 22464482040 (.leaf 22148549280) (.leaf 22580878320))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20175355200 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18332414100 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 23473249800 (.node 22839536720 (.node 22710207520 (.node 22680646560 (.leaf 22658475840) .empty) (.leaf 22813670880)) (.node 23046463440 (.leaf 22968865920) (.leaf 23250156930))) (.node 23919435540 (.node 23709026880 (.leaf 23545304640) (.leaf 23914144800)) (.node 24106962880 (.leaf 23956470720) (.leaf 24210426240))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 25374389040 (.node 24942060000 (.node 24509730960 (.node 24409962720 (.leaf 24365621280) .empty) (.leaf 24819268320)) (.node 25245059840 (.leaf 25141596480) (.leaf 25257992760))) (.node 25503718240 (.node 25451986560 (.leaf 25411145760) (.leaf 25474157280)) (.node 25762376640 (.leaf 25607181600) (.leaf 25935829920))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 24265200960 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 27003936960 (.node 26712946260 (.node 26502537600 (.node 26338815360 (.leaf 26266760520) .empty) (.leaf 26707655520)) (.node 26792307360 (.leaf 26749981440) (.leaf 26900473600))) (.node 27585918360 (.node 27159132000 (.leaf 27058711680) (.leaf 27203473440)) (.node 27735570720 (.leaf 27612779040) (.leaf 27935107200))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 29060271240 (.node 28555887360 (.node 28297228960 (.node 28245497280 (.leaf 28167899760) .empty) (.leaf 28400692320)) (.node 28729340640 (.leaf 28723020480) (.leaf 28837178370))) (.node 29501166240 (.node 29132326080 (.leaf 29111322240) (.leaf 29296048320)) (.node 29543492160 (.leaf 29506456980) (.leaf 29585818080))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 28038570560 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 26043667650 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 22617635040 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14588333760 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 30883812960 (.node 30529081440 (.node 29996984160 (.node 29952642720 (.leaf 29797447680) .empty) (.leaf 30406289760)) (.node 30728617920 (.leaf 30573422880) (.leaf 30832081280))) (.node 31349398080 (.node 31090739680 (.node 31039008000 (.leaf 30961410480) .empty) (.leaf 31194203040)) (.node 31522851360 (.leaf 31516531200) (.leaf 31630689090))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 32746153440 (.node 32337002880 (.node 32125373280 (.node 31925836800 (.leaf 31904832960) .empty) (.leaf 32299967700)) (.node 32416363980 (.leaf 32379328800) (.leaf 32590958400))) (.node 33199800480 (.node 32862549720 (.leaf 32790494880) (.leaf 33193480320)) (.node 33366933600 (.leaf 33322592160) (.leaf 33522128640))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 31853781960 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 68369384160 (.node 68027159200 (.node 67811103360 (.node 33754921200 (.leaf 33677323680) .empty) (.leaf 67975427520)) (.node 68073445440 (.leaf 68041939680) (.leaf 68285817600))) (.node 68848399620 (.node 68779620000 (.leaf 68574036960) (.leaf 68821945920)) (.node 69006366000 (.leaf 68906597760) (.leaf 69139390320))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 69604975440 (.node 69479625600 (.node 69423914560 (.node 69372182880 (.leaf 69294585360) .empty) (.leaf 69438695040)) (.node 69517678230 (.leaf 69481732320) (.leaf 69527377920))) (.node 70303353120 (.node 69970792320 (.leaf 69682572960) (.leaf 70186956840)) (.node 70768938240 (.leaf 70604614080) (.leaf 70820669920))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 69165256160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 33625592000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 71799876720 (.node 71615456640 (.node 71162894880 (.node 71079328320 (.leaf 70866956160) .empty) (.leaf 71573130720)) (.node 71657782560 (.leaf 71641910340) (.leaf 71700108480))) (.node 72165693600 (.node 72010498560 (.node 71958766880 (.leaf 71932901040) .empty) (.leaf 72088096080)) (.node 72232205760 (.leaf 72217425280) (.leaf 72273136320))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 73872839040 (.node 72980467560 (.node 72476083680 (.node 72398486160 (.leaf 72311188950) .empty) (.leaf 72764303040)) (.node 73562448960 (.leaf 73096863840) (.leaf 73628961120))) (.node 74408967360 (.node 73989235320 (.leaf 73956405600) (.leaf 74366641440)) (.node 74451293280 (.leaf 74435421060) (.leaf 74493619200))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 72275243040 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 75066647040 (.node 74881606800 (.node 74752277600 (.node 74726411760 (.leaf 74593387440) .empty) (.leaf 74804009280)) (.node 75010936000 (.leaf 74959204320) (.leaf 75025716480))) (.node 75557813760 (.node 75104699670 (.leaf 75068753760) (.leaf 75269594400)) (.node 75890374560 (.leaf 75773978280) (.leaf 76176888480))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 77287129920 (.node 76937941080 (.node 76749916320 (.node 76739382720 (.leaf 76422471840) .empty) (.leaf 76782746040)) (.node 77228931780 (.leaf 77202478080) (.leaf 77244804000))) (.node 77545788320 (.node 77386898160 (.leaf 77360643360) (.leaf 77519922480)) (.node 77675117520 (.leaf 77597520000) (.leaf 77752715040))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 76355959680 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 74567132640 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 70835450400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 78683885280 (.node 78063105120 (.node 77862264480 (.node 77860157760 (.leaf 77819227200) .empty) (.leaf 77898210390)) (.node 78351324480 (.leaf 78251556240) (.leaf 78567489000))) (.node 79532893440 (.node 79149470400 (.node 78970399200 (.leaf 78942543680) .empty) (.leaf 79215982560)) (.node 79995988800 (.leaf 79576256760) (.leaf 80022442500))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 80612737920 (.node 80391030720 (.node 80313433200 (.node 80235835680 (.leaf 80080640640) .empty) (.leaf 80339299040)) (.node 80546225760 (.leaf 80468628240) (.leaf 80597957440))) (.node 81360999720 (.node 81045066960 (.leaf 80653668480) (.leaf 81060819840)) (.node 81736054400 (.leaf 81477396000) (.leaf 81763909920))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 80038314720 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 83029346400 (.node 82789499520 (.node 82326404160 (.node 82146674610 (.leaf 82009493280) .empty) (.leaf 82369767480)) (.node 82831825440 (.leaf 82815953220) (.leaf 82874151360))) (.node 83262138960 (.node 83132809760 (.leaf 83106943920) (.leaf 83184541440)) (.node 83391468160 (.leaf 83339736480) (.leaf 83406248640))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 84803004000 (.node 84270906720 (.node 83997033120 (.node 83854330560 (.leaf 83838577680) .empty) (.leaf 84154510440)) (.node 84557420640 (.leaf 84529565120) (.leaf 84736491840))) (.node 85583010240 (.node 85119914880 (.leaf 84940185330) (.leaf 85163278200)) (.node 85625336160 (.leaf 85609463940) (.leaf 85667662080))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 83447179200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 81942981120 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 86632088400 (.node 86055649680 (.node 85926320480 (.node 85900454640 (.leaf 85822857120) .empty) (.leaf 85978052160)) (.node 86199759360 (.leaf 86133247200) (.leaf 86240689920))) (.node 87350931360 (.node 86948021160 (.leaf 86790543840) (.leaf 87064417440)) (.node 87596514720 (.leaf 87554507040) (.leaf 87733696050))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 88926757920 (.node 88616367840 (.node 88461172800 (.node 88418846880 (.leaf 88402974660) .empty) (.leaf 88590502000)) (.node 88719831200 (.leaf 88693965360) (.leaf 88849160400))) (.node 89857928160 (.node 89425599120 (.leaf 89275946760) (.leaf 89584054560)) (.node 90348017760 (.leaf 90144442080) (.leaf 90390025440))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 87956788920 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 91642671120 (.node 91384012720 (.node 91212357600 (.node 91196485380 (.leaf 90750299640) .empty) (.leaf 91254683520)) (.node 91487476080 (.leaf 91409878560) (.leaf 91513341920))) (.node 92651438880 (.node 92219109840 (.leaf 91720268640) (.leaf 92377565280)) (.node 93183536160 (.leaf 92937952800) (.leaf 93320717490))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 94280986800 (.node 94048194240 (.node 93989996100 (.node 93815401680 (.leaf 93789535840) .empty) (.leaf 94005868320)) (.node 94106392380 (.leaf 94090520160) (.leaf 94203389280))) (.node 94912852320 (.node 94436181840 (.leaf 94306852640) (.leaf 94552578120)) (.node 95158435680 (.leaf 95012620560) (.leaf 95444949600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 93543810360 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 90527206770 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 85796991280 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 77804446720 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 29693984320 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 53 6 27935107200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 25374389040 =
      [0, 698377680, 698377680, 28633484880, 28633484880, 34686091440, 44230586400, 44230586400, 45394549200, 45394549200, 50981570640, 67044257280, 77752715040, 77752715040, 84969284400, 96608912400, 100100800800, 100100800800, 111274843680, 111274843680, 122914471680] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 6 25374389040 = 27935107200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 53 6 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 53 6 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 53 6 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 53 6 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 53 6 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 53 6 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 53 6 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 53 6 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 53 6 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 53 6 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 53 6 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 53 6 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 53 6 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 53 6 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 53 6 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 53 6 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 53 6 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 53 6 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 53 6 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 53 6 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 53 6 20 phases = true := by
  decide +kernel

theorem exactSample_53_6 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((27935107200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 53 6 (by decide) 27935107200 25374389040 phases ?_ phasesBound witnessGap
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
