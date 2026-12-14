import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1357956600 (.node 821620800 (.node 537213600 (.node 290990700 (.leaf 258658400) .empty) (.leaf 665121600)) (.node 1018467450 (.leaf 931170240) (.leaf 1058148000))) (.node 1662804000 (.node 1513151640 (.node 1432569600 (.leaf 1396755360) .empty) (.leaf 1551950400)) (.node 1715313600 (.leaf 1707145440) (.leaf 1745944200))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3325608000 (.node 2686068000 (.node 2494206000 (.node 2198596400 (.leaf 1995364800) .empty) (.leaf 2539555200)) (.node 2993047200 (.leaf 2845242400) (.leaf 3012609600))) (.node 3939566400 (.node 3724680960 (.leaf 3491888400) (.leaf 3879876000)) (.node 4138534400 (.leaf 3957473520) (.leaf 4190266080))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5431826400 (.node 4914509600 (.node 4267863600 (.node 4245040800 (.leaf 4232592000) .empty) (.leaf 4323290400)) (.node 5193064800 (.leaf 4946841900) (.leaf 5320972800))) (.node 5897411520 (.node 5674318650 (.leaf 5587021440) (.leaf 5713999200)) (.node 6052606560 (.leaf 6013807800) (.leaf 6207801600))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7407036000 (.node 6854447600 (.node 6518191680 (.node 6401795400 (.leaf 6371164800) .empty) (.leaf 6651216000)) (.node 7195406400 (.leaf 7150057200) (.leaf 7341919200))) (.node 8147739600 (.node 7648898400 (.leaf 7501093600) (.leaf 7668460800)) (.node 8535727200 (.leaf 8380532160) (.leaf 8595417600))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6318655200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4219365150 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9602693100 (.node 8923714800 (.node 8888443200 (.node 8875216350 (.leaf 8794385600) .empty) (.leaf 8900892000)) (.node 8979141600 (.leaf 8944135200) (.leaf 9570360800))) (.node 10242872640 (.node 9976824000 (.node 9848916000 (.leaf 9829019200) .empty) (.leaf 10087677600)) (.node 10553262720 (.leaf 10369850400) (.leaf 10669659000))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11805908400 (.node 11102414400 (.node 11057646600 (.node 10974506400 (.leaf 10863652800) .empty) (.leaf 11091880800)) (.node 11348637300 (.leaf 11174042880) (.leaf 11510298800))) (.node 12156944800 (.node 11997770400 (.leaf 11851257600) (.leaf 12062887200)) (.node 12324312000 (.leaf 12304749600) (.leaf 12415603200))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10708457760 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13599986400 (.node 13269175920 (.node 13191578400 (.node 13036383360 (.leaf 12803590800) .empty) (.leaf 13251268800)) (.node 13531067550 (.leaf 13450236800) (.leaf 13544294400))) (.node 14504767200 (.node 14258544300 (.leaf 13634992800) (.leaf 14484870400)) (.node 14743528800 (.leaf 14632675200) (.leaf 14898723840))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15713497800 (.node 15325510200 (.node 15209113920 (.node 15053918880 (.leaf 15025701600) .empty) (.leaf 15247912680)) (.node 15519504000 (.leaf 15364308960) (.leaf 15630357600))) (.node 16004488500 (.node 15758265600 (.leaf 15747732000) (.leaf 15829894080)) (.node 16461759600 (.leaf 16172956800) (.leaf 16718738400))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14937522600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12570798240 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8613324720 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17925027120 (.node 17459442000 (.node 17071454400 (.node 16980163200 (.leaf 16960600800) .empty) (.leaf 17226649440)) (.node 17847429600 (.leaf 17692234560) (.leaf 17907120000))) (.node 18290844000 (.node 18186918750 (.node 18106088000 (.leaf 17958283200) .empty) (.leaf 18200145600)) (.node 19140721600 (.leaf 18914395500) (.leaf 19160618400))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19893182400 (.node 19593373800 (.node 19399380000 (.node 19288526400 (.leaf 19205386200) .empty) (.leaf 19554575040)) (.node 19709770080 (.leaf 19681552800) (.leaf 19864965120))) (.node 20286208800 (.node 20020160160 (.leaf 19981361400) (.leaf 20175355200)) (.node 20403583200 (.leaf 20369349000) (.leaf 20414116800))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19171152000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21882500640 (.node 21468647200 (.node 21374589600 (.node 21283891200 (.leaf 20828808000) .empty) (.leaf 21387816450)) (.node 21667615200 (.leaf 21616452000) (.leaf 21727305600))) (.node 44641396800 (.node 44563147200 (.leaf 22115293200) (.leaf 44618574000)) (.node 44696171520 (.leaf 44653845600) (.leaf 44865475200))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 46041195200 (.node 45394549200 (.node 45088243200 (.node 45006561600 (.leaf 44946871200) .empty) (.leaf 45161756640)) (.node 45685539900 (.leaf 45560829600) (.leaf 45893390400))) (.node 46558512000 (.node 46346882400 (.leaf 46200369600) (.leaf 46392231600)) (.node 47024097120 (.leaf 46891072800) (.leaf 47140493400))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 44928964080 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20660339700 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 48064816800 (.node 47528481000 (.node 47453868000 (.node 47389914000 (.leaf 47334487200) .empty) (.leaf 47489682240)) (.node 47867970150 (.leaf 47828289600) (.leaf 47981133200))) (.node 48886437600 (.node 48595446900 (.leaf 48221316000) (.leaf 48627779200)) (.node 49274425200 (.leaf 49218998400) (.leaf 49297248000))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 50050400400 (.node 49662412800 (.node 49584815280 (.node 49521326400 (.leaf 49352022720) .empty) (.leaf 49602722400)) (.node 49817607840 (.leaf 49744094400) (.leaf 49921071200))) (.node 50856220800 (.node 50341391100 (.leaf 50216680800) (.leaf 50697046400)) (.node 51048082800 (.leaf 51002733600) (.leaf 51214363200))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 49309696800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 52184332200 (.node 51990338400 (.node 51796344600 (.node 51679948320 (.leaf 51546924000) .empty) (.leaf 51835143360)) (.node 52109719200 (.leaf 52045765200) (.leaf 52145533440))) (.node 52636984400 (.node 52484140800 (.leaf 52317064800) (.leaf 52523821350)) (.node 52877167200 (.leaf 52720668000) (.leaf 53251298100))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 54258573600 (.node 53930276400 (.node 53775081360 (.node 53542288800 (.leaf 53363217600) .empty) (.leaf 53874849600)) (.node 54177177600 (.leaf 54007873920) (.leaf 54240666480))) (.node 54706251600 (.node 54473459040 (.leaf 54318264000) (.leaf 54576922400)) (.node 54997242300 (.leaf 54872532000) (.leaf 55352897600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 53283630400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 51488236800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 47179292160 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16812796000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 56452195800 (.node 55870214400 (.node 55703934000 (.node 55658584800 (.leaf 55611556000) .empty) (.leaf 55724719050)) (.node 56202775200 (.leaf 56144088000) (.leaf 56335799520))) (.node 56801384640 (.node 56701616400 (.node 56646189600 (.leaf 56490994560) .empty) (.leaf 56765570400)) (.node 57139992000 (.leaf 56972916000) (.leaf 57179672550))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 58430932560 (.node 57907149300 (.node 57376519200 (.node 57351621600 (.leaf 57292835600) .empty) (.leaf 57533018400)) (.node 58019068800 (.leaf 57939481600) (.leaf 58198140000))) (.node 58833028800 (.node 58586127600 (.leaf 58530700800) (.leaf 58663725120)) (.node 58974115200 (.leaf 58896517680) (.leaf 59129310240))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 57200457600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 60380570250 (.node 59653093500 (.node 59545886400 (.node 59528383200 (.leaf 59362102800) .empty) (.leaf 59567508000)) (.node 60267407200 (.leaf 60167923200) (.leaf 60314436000))) (.node 60836455680 (.node 60720059400 (.leaf 60526065600) (.leaf 60799939200)) (.node 60991650720 (.leaf 60858626400) (.leaf 61108047000))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 62563000500 (.node 61795843200 (.node 61421421600 (.node 61357467600 (.leaf 61302040800) .empty) (.leaf 61457235840)) (.node 62007472800 (.leaf 61856308800) (.leaf 62188869600))) (.node 63086783760 (.node 62674920000 (.leaf 62595332800) (.leaf 62853991200)) (.node 63241978800 (.leaf 63186552000) (.leaf 63319576320))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 61146845760 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 59232773600 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 64308944700 (.node 64017954000 (.node 63888624800 (.node 63629966400 (.leaf 63552368880) .empty) (.leaf 63928418400)) (.node 64201737600 (.leaf 64184234400) (.leaf 64223359200))) (.node 65181916800 (.node 64970287200 (.node 64923258400 (.leaf 64823774400) .empty) (.leaf 65036421450)) (.node 65455790400 (.leaf 65375910600) (.leaf 65492306880))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 66663324000 (.node 66013318800 (.node 65802696960 (.node 65763898200 (.leaf 65647501920) .empty) (.leaf 65957892000)) (.node 66113087040 (.leaf 66077272800) (.leaf 66512160000))) (.node 67251184000 (.node 67011001200 (.leaf 66774708000) (.leaf 67218851700)) (.node 67509842400 (.leaf 67330771200) (.leaf 67646779200))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 65514477600 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 68840085600 (.node 68208220080 (.node 67975427520 (.node 67897830000 (.leaf 67842403200) .empty) (.leaf 68144731200)) (.node 68544476000 (.leaf 68285817600) (.leaf 68584269600))) (.node 69692272650 (.node 68964795900 (.leaf 68879210400) (.leaf 69626138400)) (.node 69992963040 (.leaf 69837768000) (.leaf 70031761800))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 71168011200 (.node 70669170000 (.node 70419749400 (.node 70303353120 (.leaf 70186956840) .empty) (.leaf 70613743200)) (.node 70768938240 (.leaf 70733124000) (.leaf 70872401600))) (.node 71907035200 (.node 71430559200 (.leaf 71319175200) (.leaf 71666852400)) (.node 72165693600 (.leaf 71986622400) (.leaf 72302630400))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 70148158080 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 67742634960 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 63488880000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 73240120800 (.node 72864071280 (.node 72631278720 (.node 72553681200 (.leaf 72498254400) .empty) (.leaf 72800582400)) (.node 72941668800 (.leaf 72893170350) (.leaf 73200327200))) (.node 74281989600 (.node 73620647100 (.node 73535061600 (.leaf 73495936800) .empty) (.leaf 74003529600)) (.node 74493619200 (.leaf 74348123850) (.leaf 74648814240))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 75823862400 (.node 75325021200 (.node 75075600600 (.node 74959204320 (.leaf 74804009280) .empty) (.leaf 75269594400)) (.node 75528252800 (.leaf 75388975200) (.leaf 75726050400))) (.node 76642473600 (.node 76322703600 (.leaf 75975026400) (.leaf 76562886400)) (.node 76958481600 (.leaf 76821544800) (.leaf 77054337360))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 74687613000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 78276498300 (.node 77597520000 (.node 77456433600 (.node 77287129920 (.leaf 77209532400) .empty) (.leaf 77549021550)) (.node 77895972000 (.leaf 77856178400) (.leaf 78151788000))) (.node 79304665440 (.node 78659380800 (.leaf 78502824400) (.leaf 79149470400)) (.node 79459860480 (.leaf 79343464200) (.leaf 79615055520))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 80978554800 (.node 80381901600 (.node 80147152800 (.node 80022442500 (.leaf 79925445600) .empty) (.leaf 80184104000)) (.node 80479713600 (.leaf 80442762400) (.leaf 80630877600))) (.node 81244603440 (.node 81218737600 (.leaf 81089408400) (.leaf 81232351200)) (.node 81477396000 (.leaf 81298324800) (.leaf 81614332800))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 79731451800 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 77154105600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 82807639200 (.node 82204872750 (.node 81942981120 (.node 81865383600 (.leaf 81809956800) .empty) (.leaf 82112284800)) (.node 82512029600 (.leaf 82323914400) (.leaf 82551823200))) (.node 83611327800 (.node 83158675600 (.leaf 82932349500) (.leaf 83339736480)) (.node 83921717880 (.leaf 83805321600) (.leaf 83960516640))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 85098613600 (.node 84678293700 (.node 84387303000 (.node 84270906720 (.leaf 84115711680) .empty) (.leaf 84581296800)) (.node 85037752800 (.leaf 84803004000) (.leaf 85058820000))) (.node 85745259600 (.node 85286728800 (.leaf 85135564800) (.leaf 85634406000)) (.node 85888202400 (.leaf 85874588800) (.leaf 85900454640))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 83999315400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 87167880800 (.node 86632088400 (.node 86521234800 (.node 86366039760 (.leaf 86133247200) .empty) (.leaf 86598832320)) (.node 86860723950 (.leaf 86768136000) (.leaf 86979765600))) (.node 87814526800 (.node 87463490400 (.leaf 87207674400) (.leaf 87588200700)) (.node 87995587680 (.leaf 87879191400) (.leaf 88267179000))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 89714671200 (.node 89043154200 (.node 88655166600 (.node 88616367840 (.leaf 88461172800) .empty) (.leaf 88926757920)) (.node 89458855200 (.leaf 89334144900) (.leaf 89693604000))) (.node 90290257200 (.node 89942580000 (.leaf 89754464800) (.leaf 90061621650)) (.node 90556305840 (.leaf 90401110800) (.leaf 90789098400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 88305977760 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 85954176000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 81710188560 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 72398486160 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 55512072000 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 59 10 27159132000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (10 * (maximumGapScale / 10) : ℕ) 63629966400 =
      [0, 0, 775975200, 10863652800, 15519504000, 23279256000, 26383156800, 28711082400, 31039008000, 32590958400, 34142908800, 35694859200, 62853991200, 62853991200, 71389718400, 83805321600, 92341048800, 117172255200, 120276156000, 127259932800, 131139808800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 10 63629966400 = 27159132000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 59 10 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 59 10 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 59 10 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 59 10 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 59 10 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 59 10 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 59 10 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 59 10 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 59 10 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 59 10 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 59 10 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 59 10 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 59 10 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 59 10 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 59 10 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 59 10 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 59 10 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 59 10 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 59 10 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 59 10 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 59 10 20 phases = true := by
  decide +kernel

theorem exactSample_59_10 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ)/10) =
      ((27159132000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 59 10 (by decide) 27159132000 63629966400 phases ?_ phasesBound witnessGap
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
