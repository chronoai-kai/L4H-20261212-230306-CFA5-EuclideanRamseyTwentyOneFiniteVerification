import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 931170240 (.node 465585120 (.node 129329200 (.leaf 0) (.leaf 332560800)) (.node 775975200 (.leaf 646646000) (.leaf 831402000))) (.node 1293292000 (.node 1041440400 (.leaf 997682400) (.leaf 1163962800)) (.node 1551950400 (.leaf 1396755360) (.leaf 1574773200))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2457254800 (.node 2095133040 (.node 1745944200 (.leaf 1711710000) (.leaf 1939938000)) (.node 2222110800 (.leaf 2161645200) (.leaf 2327925600))) (.node 3159327600 (.node 2974571600 (.leaf 2660486400) (.leaf 3103900800)) (.node 3259095840 (.leaf 3181498320) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1587222000 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4267863600 (.node 3879876000 (.node 3621217600 (.leaf 3491888400) (.leaf 3724680960)) (.node 4039635600 (.leaf 3915147600) (.leaf 4073869800))) (.node 4550036400 (.node 4423058640 (.leaf 4323290400) (.leaf 4489570800)) (.node 4785180400 (.leaf 4655851200) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6207801600 (.node 5587021440 (.node 5487253200 (.leaf 5431826400) (.leaf 5509423920)) (.node 5949143200 (.leaf 5819814000) (.leaf 6052606560))) (.node 6651216000 (.node 6367561200 (.leaf 6243073200) (.leaf 6595789200)) (.node 6817496400 (.leaf 6750984240) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4988412000 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3369366000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7837349520 (.node 7412605200 (.node 7113106000 (.leaf 6983776800) (.leaf 7316337600)) (.node 7759752000 (.leaf 7682154480) (.leaf 7815178800))) (.node 8380532160 (.node 8018410400 (.leaf 7914947040) (.leaf 8147739600)) (.node 8570998800 (.leaf 8535727200) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9441031600 (.node 9078909840 (.node 8923714800 (.leaf 8832423600) (.leaf 8979141600)) (.node 9205887600 (.leaf 9145422000) (.leaf 9311702400))) (.node 10010080080 (.node 9740530800 (.leaf 9644263200) (.leaf 9893683800)) (.node 10143104400 (.leaf 10087677600) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8695486800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11160349200 (.node 10475665200 (.node 10264035600 (.leaf 10242872640) (.leaf 10346336000)) (.node 10863652800 (.leaf 10708457760) (.leaf 10898924400))) (.node 11639628000 (.node 11307067200 (.leaf 11251640400) (.leaf 11406835440)) (.node 12221609400 (.leaf 11768957200) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12969871200 (.node 12570798240 (.node 12471030000 (.leaf 12415603200) (.leaf 12493200720)) (.node 12674261600 (.leaf 12591961200) (.leaf 12803590800))) (.node 13468712400 (.node 13191578400 (.leaf 13036383360) (.leaf 13226850000)) (.node 13501968480 (.leaf 13488274800) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12338005680 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10165275120 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6877962000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14743528800 (.node 13967553600 (.node 13734761040 (.leaf 13634992800) (.leaf 13783770000)) (.node 14549535000 (.leaf 14096882800) (.leaf 14665931280))) (.node 15131516400 (.node 14821126320 (.leaf 14798955600) (.leaf 14919886800)) (.node 15364308960 (.leaf 15297796800) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 16111695600 (.node 15907491600 (.node 15816200400 (.leaf 15796638000) (.leaf 15829894080)) (.node 15962918400 (.leaf 15953137200) (.leaf 16062686640))) (.node 16993856880 (.node 16424808400 (.leaf 16295479200) (.leaf 16877460600)) (.node 17126881200 (.leaf 17071454400) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 15554775600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 18157819680 (.node 17718100400 (.node 17625722400 (.leaf 17459442000) (.leaf 17692234560)) (.node 17882701200 (.leaf 17847429600) (.leaf 18124563600))) (.node 18390612240 (.node 18281062800 (.leaf 18235417200) (.leaf 18290844000)) (.node 19088989920 (.leaf 18623404800) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20046026000 (.node 19575738000 (.node 19399380000 (.leaf 19321782480) (.leaf 19454806800)) (.node 19953648000 (.leaf 19787367600) (.leaf 20020160160))) (.node 20452489200 (.node 20175355200 (.leaf 20154934800) (.leaf 20210626800)) (.node 20563342800 (.leaf 20485745280) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 19205386200 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 17247812400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 21903663600 (.node 21616452000 (.node 21268774800 (.leaf 20951330400) (.leaf 21468647200)) (.node 21727305600 (.leaf 21649708080) (.leaf 21782732400))) (.node 22373951600 (.node 22281573600 (.leaf 22115293200) (.leaf 22348085760)) (.node 22503280800 (.leaf 22482860400) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 23944377600 (.node 23073850800 (.node 22891268400 (.leaf 22813670880) (.leaf 22936914000)) (.node 23596700400 (.leaf 23279256000) (.leaf 23796572800))) (.node 24231589200 (.node 24055231200 (.leaf 23977633680) (.leaf 24110658000)) (.node 24609499200 (.leaf 24443218800) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 22780414800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 25607181600 (.node 25108340400 (.node 24831206400 (.leaf 24701877200) (.leaf 25025200200)) (.node 25219194000 (.leaf 25141596480) (.leaf 25401776400))) (.node 26305559280 (.node 26124498400 (.leaf 25924626000) (.leaf 26272303200)) (.node 26438583600 (.leaf 26383156800) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 27436266000 (.node 27029802800 (.node 26771144400 (.leaf 26559514800) (.leaf 26937424800)) (.node 27353125800 (.leaf 27159132000) (.leaf 27391924560))) (.node 27935107200 (.node 27547119600 (.leaf 27469522080) (.leaf 27729702000)) (.node 28252551600 (.leaf 28193765600) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 26526099600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 24676011360 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 20608988400 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13579566000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 29681051400 (.node 28887440400 (.node 28711082400 (.leaf 28633484880) (.leaf 28854025200)) (.node 29357728400 (.leaf 29099070000) (.leaf 29487057600))) (.node 29875045200 (.node 29764191600 (.leaf 29719850160) (.leaf 29797447680)) (.node 30194564400 (.leaf 30057627600) (.leaf 30263032800))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 31215366000 (.node 30961410480 (.node 30761874000 (.leaf 30580477200) (.leaf 30928154400)) (.node 31168337200 (.leaf 31039008000) (.leaf 31194203040))) (.node 31892580720 (.node 31685654000 (.leaf 31426995600) (.leaf 31814983200)) (.node 32047775760 (.leaf 32008977000) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 30521691200 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 32908402800 (.node 32522490000 (.node 32202970800 (.leaf 32125373280) (.leaf 32273514000)) (.node 32849616800 (.leaf 32590958400) (.leaf 32897264400))) (.node 33366933600 (.node 33256080000 (.leaf 33089799600) (.leaf 33289336080)) (.node 33754921200 (.leaf 33496262800) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 34601439600 (.node 34375701360 (.node 34220506320 (.leaf 34142908800) (.leaf 34336902600)) (.node 34453298880 (.leaf 34420042800) (.leaf 34530896400))) (.node 35236328400 (.node 34918884000 (.leaf 34850415600) (.leaf 35225190000)) (.node 35462066640 (.leaf 35417725200) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 34013579600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 32092117200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 36747968400 (.node 36341505200 (.node 35824188400 (.leaf 35617261680) (.leaf 36082846800)) (.node 36548431920 (.leaf 36470834400) (.leaf 36703626960))) (.node 37178341200 (.node 36858822000 (.leaf 36781224480) (.leaf 36929365200)) (.node 74599434000 (.leaf 37246809600) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 75812777040 (.node 75234322800 (.node 74881606800 (.leaf 74726411760) (.leaf 75075600600)) (.node 75269594400 (.leaf 75246771600) (.leaf 75657582000))) (.node 76174898800 (.node 75890374560 (.leaf 75823862400) (.leaf 75990142800)) (.node 76355959680 (.leaf 76292470800) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 74659899600 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 77495418000 (.node 76987825200 (.node 76821544800 (.leaf 76692215600) (.leaf 76927359600)) (.node 77209532400 (.leaf 77054337360) (.leaf 77403526200))) (.node 78140702640 (.node 77597520000 (.leaf 77574697200) (.leaf 77985507600)) (.node 78218300160 (.leaf 78151788000) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 79255285200 (.node 78683885280 (.node 78502824400 (.leaf 78373495200) (.leaf 78620396400)) (.node 79020141200 (.leaf 78816909600) (.leaf 79149470400))) (.node 79731451800 (.node 79382262960 (.leaf 79315750800) (.leaf 79615055520)) (.node 79902622800 (.leaf 79823343600) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 78318068400 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 76488984000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 35584005600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 80948322000 (.node 80479713600 (.node 80313433200 (.leaf 80039559600) (.leaf 80468628240)) (.node 80701420800 (.leaf 80546225760) (.leaf 80830750000))) (.node 81583210800 (.node 81348066800 (.leaf 81011810880) (.leaf 81477396000)) (.node 81710188560 (.leaf 81643676400) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 83029346400 (.node 82641358800 (.node 82253371200 (.leaf 82142517600) (.leaf 82367485200)) (.node 82807639200 (.leaf 82796553840) (.leaf 82874151360))) (.node 83675992400 (.node 83276247600 (.leaf 83158675600) (.leaf 83339736480)) (.node 83866582800 (.leaf 83805321600) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 81994712800 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 84969284400 (.node 84322638400 (.node 83971602000 (.leaf 83911136400) (.leaf 84038114160)) (.node 84581296800 (.leaf 84470443200) (.leaf 84695410800))) (.node 85357272000 (.node 85135564800 (.leaf 85124479440) (.leaf 85202076960)) (.node 85551265800 (.leaf 85486601200) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 86650564000 (.node 86210844720 (.node 86133247200 (.leaf 85667662080) (.leaf 86194508400)) (.node 86299527600 (.leaf 86239062000) (.leaf 86366039760))) (.node 87160273200 (.node 86909222400 (.leaf 86798368800) (.leaf 87023336400)) (.node 87452405040 (.leaf 87297210000) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 85604173200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 83882919120 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 88627453200 (.node 87932098800 (.node 87814526800 (.leaf 87685197600) (.leaf 87879191400)) (.node 88461172800 (.leaf 87995587680) (.leaf 88538770320))) (.node 89237148000 (.node 88719831200 (.leaf 88693965360) (.leaf 89126294400)) (.node 89625135600 (.leaf 89488198800) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 90955378800 (.node 90260024400 (.node 90207117000 (.leaf 90142452400) (.leaf 90237747600)) (.node 90789098400 (.leaf 90323513280) (.leaf 90866695920))) (.node 91565073600 (.node 91047756800 (.leaf 91021890960) (.leaf 91454220000)) (.node 91816124400 (.leaf 91720268640) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 90013123200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 93194621520 (.node 92565673200 (.node 92470378000 (.leaf 92341048800) (.leaf 92535042600)) (.node 92651438880 (.leaf 92587950000) (.leaf 93117024000))) (.node 93892999200 (.node 93375682400 (.leaf 93283304400) (.leaf 93782145600)) (.node 94280986800 (.leaf 94144050000) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 96110071200 (.node 94979364480 (.node 94862968200 (.leaf 94798303600) (.leaf 94915875600)) (.node 95522547120 (.leaf 95444949600) (.leaf 95611230000))) (.node 97243801200 (.node 96996900000 (.leaf 96608912400) (.leaf 97126229200)) (.node 97772875200 (.leaf 97307290080) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 94668974400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 91953061200 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 87463490400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 79925445600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 28600228800 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 52 5 27113486400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (52 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 30194564400 =
      [0, 11228817600, 11502691200, 16021605600, 19034215200, 19992772800, 19992772800, 47106259200, 47790943200, 56007151200, 62032370400, 65866600800, 66277411200, 75315240000, 75452176800, 89693604000, 94760265600, 95581886400, 102702600000, 118176458400, 118724205600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 52 5 30194564400 = 27113486400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 52 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 52 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 52 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 52 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 52 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 52 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 52 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 52 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 52 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 52 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 52 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 52 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 52 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 52 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 52 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 52 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 52 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 52 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 52 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 52 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 52 5 20 phases = true := by
  decide +kernel

theorem exactSample_52_5 :
    ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((27113486400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 52 5 (by decide) 27113486400 30194564400 phases ?_ phasesBound witnessGap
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
