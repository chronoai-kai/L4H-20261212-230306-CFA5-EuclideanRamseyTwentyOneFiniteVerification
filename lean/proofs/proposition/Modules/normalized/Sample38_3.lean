import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 764889840 (.node 359770320 (.node 232792560 (.node 66512160 (.leaf 21162960) .empty) (.leaf 340235280)) (.node 698377680 (.leaf 465585120) (.leaf 750109360))) (.node 931170240 (.node 798145920 (.leaf 775975200) (.leaf 801841040)) (.node 1163962800 (.leaf 944863920) (.leaf 1222160940))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2161645200 (.node 1629547920 (.node 1463267520 (.node 1417918320 (.leaf 1319157840) .empty) (.leaf 1557919440)) (.node 1862340480 (.leaf 1736990640) (.leaf 2146864720))) (.node 2228157360 (.node 2194901280 (.leaf 2172730560) (.leaf 2198596400)) (.node 2341619280 (.leaf 2327925600) (.leaf 2560718160))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1280359080 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3569485920 (.node 3026303280 (.node 2860022880 (.node 2814673680 (.leaf 2677114440) .empty) (.leaf 2954674800)) (.node 3543620080 (.leaf 3133746000) (.leaf 3558400560))) (.node 3647083440 (.node 3595351760 (.leaf 3591656640) (.leaf 3624912720)) (.node 3738374640 (.leaf 3724680960) (.leaf 3872821680))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4751706960 (.node 4293729440 (.node 4073869800 (.leaf 4015671660) (.leaf 4211429040)) (.node 4423058640 (.leaf 4351430160) (.leaf 4530501360))) (.node 4992107120 (.node 4966241280 (.leaf 4955155920) (.leaf 4988412000)) (.node 5043838800 (.leaf 5021668080) (.leaf 5121436320))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3957473520 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2618916300 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5819814000 (.node 5608184400 (.node 5470625160 (.node 5412427020 (.leaf 5354228880) .empty) (.leaf 5587021440)) (.node 5742216480 (.leaf 5690484800) (.leaf 5748185520))) (.node 6362996640 (.node 6148462320 (.leaf 6130204080) (.leaf 6351911280)) (.node 6388862480 (.leaf 6385167360) (.leaf 6418423440))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7138971840 (.node 6983776800 (.node 6666332400 (.leaf 6518191680) (.leaf 6750984240)) (.node 7087240160 (.leaf 7004939760) (.leaf 7116801120))) (.node 7545217680 (.node 7216569360 (.leaf 7144940880) (.leaf 7526959440)) (.node 7759752000 (.leaf 7748666640) (.leaf 7781922720))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6440594160 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8513556480 (.node 8147739600 (.node 7914947040 (.node 7837349520 (.leaf 7815178800) .empty) (.leaf 8063087760)) (.node 8380532160 (.leaf 8362625040) (.leaf 8401695120))) (.node 8923714800 (.node 8541696240 (.leaf 8535727200) (.leaf 8613324720)) (.node 9156507360 (.leaf 8941973040) (.leaf 9178678080))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9777287520 (.node 9311702400 (.node 9211934160 (.leaf 9208239040) (.leaf 9234104880)) (.node 9544494960 (.leaf 9459843120) (.leaf 9759380400))) (.node 9955305360 (.node 9932482560 (.leaf 9910311840) (.leaf 9938451600)) (.node 10320470160 (.leaf 10010080080) (.leaf 10553262720))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9182373200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7785617840 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5269577040 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11156135760 (.node 10824854040 (.node 10630860240 (.node 10608689520 (.leaf 10604994400) .empty) (.leaf 10708457760)) (.node 10883052180 (.leaf 10856598480) (.leaf 10941250320))) (.node 11335206960 (.node 11307067200 (.leaf 11174042880) (.leaf 11329237920)) (.node 11406835440 (.leaf 11352060720) (.leaf 11717225520))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 12552891120 (.node 12221609400 (.node 12005444880 (.node 12001749760 (.leaf 11975883920) .empty) (.leaf 12027615600)) (.node 12279807540 (.leaf 12253353840) (.leaf 12338005680))) (.node 12748816080 (.node 12703822560 (.leaf 12570798240) (.leaf 12725993280)) (.node 13113980880 (.leaf 12803590800) (.leaf 13269175920))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 11914746480 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 13949646480 (.node 13618364760 (.node 13424370960 (.node 13402200240 (.leaf 13372639280) .empty) (.leaf 13435456320)) (.node 13676562900 (.leaf 13650109200) (.leaf 13734761040))) (.node 14145571440 (.node 14100577920 (.leaf 13967553600) (.leaf 14122748640)) (.node 14433138720 (.leaf 14200346160) (.leaf 14665931280))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 15131516400 (.node 14865467760 (.node 14821126320 (.leaf 14798955600) (.leaf 14832211680)) (.node 15046864560 (.leaf 15015120120) (.leaf 15073318260))) (.node 15364308960 (.node 15167330640 (.leaf 15158903760) (.leaf 15346401840)) (.node 15519504000 (.leaf 15497333280) (.leaf 15829894080))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 14708257200 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 13311501840 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 16555659120 (.node 16411875480 (.node 16228967040 (.node 16217881680 (.leaf 16195710960) .empty) (.leaf 16262223120)) (.node 16470073620 (.leaf 16443619920) (.leaf 16528271760))) (.node 16916259360 (.node 16743157200 (.leaf 16564086000) (.leaf 16761064320)) (.node 17226649440 (.leaf 16993856880) (.leaf 17304246960))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 17925027120 (.node 17658978480 (.node 17614637040 (.leaf 17592466320) (.leaf 17625722400)) (.node 17692234560 (.leaf 17666368720) (.leaf 17808630840))) (.node 18157819680 (.node 17960841360 (.leaf 17952414480) (.leaf 18139912560)) (.node 18623404800 (.leaf 18313014720) (.leaf 18701002320))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 17501767920 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 19321782480 (.node 19055733840 (.node 19022477760 (.node 19011392400 (.leaf 18989221680) .empty) (.leaf 19037258240)) (.node 19088989920 (.leaf 19063124080) (.leaf 19205386200))) (.node 19709770080 (.node 19357596720 (.leaf 19349169840) (.leaf 19554575040)) (.node 19956671280 (.leaf 19754111520) (.leaf 20020160160))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 20459879440 (.node 20408147760 (.node 20362502160 (.leaf 20295278640) (.leaf 20385977040)) (.node 20434013600 (.leaf 20419233120) (.leaf 20452489200))) (.node 20754352080 (.node 20602141560 (.leaf 20485745280) (.leaf 20718537840)) (.node 21150866880 (.leaf 21106525440) (.leaf 21353426640))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 20097757680 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 18898523280 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 16105012560 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10579128560 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 21882500640 (.node 21815988480 (.node 21759257520 (.node 21692034000 (.leaf 21494513040) .empty) (.leaf 21804903120)) (.node 21849244560 (.leaf 21830768960) (.leaf 21856634800))) (.node 22115293200 (.node 21972036240 (.leaf 21940698780) (.leaf 21998896920)) (.node 22503280800 (.leaf 22151107440) (.leaf 22547622240))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 23279256000 (.node 23156012880 (.node 22891268400 (.node 22813670880 (.leaf 22750182000) .empty) (.leaf 23088789360)) (.node 23245999920 (.leaf 23201658480) (.leaf 23253390160))) (.node 23512048560 (.node 23368791600 (.leaf 23337454140) (.leaf 23395652280)) (.node 23822438640 (.leaf 23547862800) (.leaf 23900036160))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 22580878320 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 24642755280 (.node 24288023760 (.node 24146937360 (.node 23977633680 (.leaf 23951767840) .empty) (.leaf 24210426240)) (.node 24552768240 (.leaf 24485544720) (.leaf 24598413840))) (.node 24765546960 (.node 24676011360 (.leaf 24650145520) (.leaf 24734209500)) (.node 24908803920 (.leaf 24792407640) (.leaf 24944618160))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 25839974160 (.node 25543692720 (.node 25341132960 (.leaf 25296791520) (.leaf 25348523200)) (.node 25607181600 (.leaf 25566100560) (.leaf 25684779120))) (.node 26072766720 (.node 26039510640 (.leaf 25995169200) (.leaf 26046900880)) (.node 26162302320 (.leaf 26130964860) (.leaf 26189163000))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 25219194000 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 23944377600 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 27391924560 (.node 26962855920 (.node 26745278560 (.node 26737888320 (.leaf 26615949360) .empty) (.leaf 26940448080)) (.node 27081534480 (.leaf 27003936960) (.leaf 27236729520))) (.node 27495387920 (.node 27443656240 (.leaf 27436266000) (.leaf 27469522080)) (.node 27527720220 (.leaf 27502778160) (.leaf 27559057680))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 28478289840 (.node 28134643680 (.node 27998596080 (.leaf 27702314640) (.leaf 28012704720)) (.node 28359611280 (.leaf 28337203440) (.leaf 28400692320))) (.node 28840411600 (.node 28776741840 (.leaf 28633484880) (.leaf 28833021360)) (.node 28892143280 (.leaf 28866277440) (.leaf 28899533520))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 27585918360 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 30229776720 (.node 29733958800 (.node 29409460080 (.node 29395351440 (.leaf 29099070000) .empty) (.leaf 29719850160)) (.node 30030240240 (.leaf 29756366640) (.leaf 30173497200))) (.node 60642461880 (.node 30263032800 (.leaf 30237166960) (.leaf 60603663120)) (.node 60758858160 (.leaf 60700660020) (.leaf 60977957040))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 61563050640 (.node 61172711600 (.node 61146845760 (.leaf 61120979920) (.leaf 61157931120)) (.node 61457235840 (.leaf 61224443280) (.leaf 61534833360))) (.node 61901658000 (.node 61690028400 (.leaf 61582585680) (.leaf 61856308800)) (.node 61991289360 (.leaf 61922820960) (.leaf 62000418480))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 60991650720 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 28955813040 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 26305559280 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 62853991200 (.node 62554686480 (.node 62517735280 (.node 62388406080 (.leaf 62155613520) .empty) (.leaf 62543601120)) (.node 62621198640 (.leaf 62569466960) (.leaf 62800269840))) (.node 63086783760 (.node 62959806000 (.leaf 62931588720) (.leaf 62979341040)) (.node 63267844640 (.leaf 63253064160) (.leaf 63298413360))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 63984697920 (.node 63785161440 (.node 63435972600 (.node 63397173840 (.leaf 63388044720) .empty) (.leaf 63552368880)) (.node 63951441840 (.leaf 63940356480) (.leaf 63966222320))) (.node 64328344080 (.node 64197025200 (.leaf 64017954000) (.leaf 64250746560)) (.node 64376096400 (.leaf 64356561360) (.leaf 64483539120))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 63319576320 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 65348197200 (.node 64793929200 (.node 64716331680 (.node 64695168720 (.leaf 64664600000) .empty) (.leaf 64784800080)) (.node 65104319280 (.leaf 64832727960) (.leaf 65337111840))) (.node 65593780560 (.node 65381453280 (.leaf 65362977680) (.leaf 65414709360)) (.node 65725099440 (.leaf 65647501920) (.leaf 65753316720))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 66229483320 (.node 66113087040 (.node 66046574880 (.leaf 65880294480) (.leaf 66061355360)) (.node 66181555440 (.leaf 66171285180) (.leaf 66190684560))) (.node 66759733040 (.node 66733867200 (.leaf 66501074640) (.leaf 66744952560)) (.node 66811464720 (.leaf 66778208640) (.leaf 66990535920))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 65772851760 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 64649819520 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 68130622560 (.node 67509842400 (.node 67194887760 (.node 67150072080 (.leaf 67121854800) .empty) (.leaf 67277049840)) (.node 67626238680 (.leaf 67568040540) (.leaf 67897830000))) (.node 68182354240 (.node 68156488400 (.leaf 68141707920) (.leaf 68174964000)) (.node 68387291280 (.leaf 68208220080) (.leaf 68441012640))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 69527377920 (.node 68964795900 (.node 68591643120 (.leaf 68546827440) (.leaf 68906597760)) (.node 69139390320 (.leaf 69022994040) (.leaf 69294585360))) (.node 69579109600 (.node 69553243760 (.leaf 69538463280) (.leaf 69571719360)) (.node 69784046640 (.leaf 69604975440) (.leaf 69837768000))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 68518610160 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 70935218640 (.node 70361551260 (.node 70070560560 (.node 69988398480 (.leaf 69943582800) .empty) (.leaf 70303353120)) (.node 70536145680 (.leaf 70419749400) (.leaf 70691340720))) (.node 71001730800 (.node 70968474720 (.leaf 70949999120) (.leaf 70975864960)) (.node 71234523360 (.leaf 71180802000) (.leaf 71312120880))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 72398486160 (.node 71816504760 (.node 71700108480 (.leaf 71385153840) (.leaf 71758306620)) (.node 72346754480 (.leaf 72088096080) (.leaf 72365230080))) (.node 72737093520 (.node 72631278720 (.leaf 72577557360) (.leaf 72708876240)) (.node 73795241520 (.leaf 73096863840) (.leaf 74493619200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 71340338160 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 69915365520 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 67044257280 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 62039217240 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 21416915520 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 38 3 19554575040) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (38 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 30263032800 =
      [0, 0, 8147739600, 8147739600, 19321782480, 19321782480, 24908803920, 24908803920, 25141596480, 25141596480, 44696171520, 44696171520, 57499762320, 57499762320, 58663725120, 58663725120, 67044257280, 67044257280, 69837768000, 79847848080, 79847848080] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 38 3 30263032800 = 19554575040 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 38 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 38 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 38 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 38 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 38 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 38 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 38 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 38 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 38 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 38 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 38 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 38 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 38 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 38 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 38 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 38 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 38 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 38 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 38 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 38 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 38 3 20 phases = true := by
  decide +kernel

theorem exactSample_38_3 :
    ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((19554575040 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 38 3 (by decide) 19554575040 30263032800 phases ?_ phasesBound witnessGap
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
