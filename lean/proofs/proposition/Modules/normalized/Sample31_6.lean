import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 465585120 (.node 203693490 (.node 129329200 (.node 49008960 (.leaf 0) .empty) (.leaf 199536480)) (.node 383423040 (.leaf 310390080) (.leaf 407386980))) (.node 677214720 (.node 631865520 (.node 620780160 (.leaf 532097280) .empty) (.leaf 672511840)) (.node 843873030 (.leaf 731633760) (.leaf 853572720))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1396755360 (.node 1217684160 (.node 1146055680 (.node 1064194560 (.leaf 1053692640) .empty) (.leaf 1181869920)) (.node 1280359080 (.leaf 1253498400) (.leaf 1345023680))) (.node 1650710880 (.node 1551950400 (.leaf 1523733120) (.leaf 1596291840)) (.node 1725403680 (.leaf 1707145440) (.leaf 1834953120))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 931170240 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2560718160 (.node 2327925600 (.node 2095133040 (.node 2017535520 (.leaf 1920538620) .empty) (.leaf 2133931800)) (.node 2460949920 (.leaf 2379657280) (.leaf 2497229280))) (.node 2987504520 (.node 2793510720 (.leaf 2741779040) (.leaf 2922839920)) (.node 3103900800 (.leaf 2993047200) (.leaf 3176933760))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3724680960 (.node 3525144480 (.node 3466022560 (.node 3425376240 (.leaf 3414290880) .empty) (.leaf 3470725440)) (.node 3637383750 (.leaf 3569485920) (.leaf 3647083440))) (.node 3975380640 (.node 3847203360 (.leaf 3841077240) (.leaf 3939566400)) (.node 4047009120 (.leaf 4011194880) (.leaf 4073869800))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3200897700 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1862340480 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4655851200 (.node 4444221600 (.node 4345461120 (.node 4317243840 (.leaf 4190266080) .empty) (.leaf 4389802560)) (.node 4539454920 (.leaf 4500656160) (.leaf 4628463840))) (.node 4888643760 (.node 4811046240 (.leaf 4714049340) (.leaf 4851887040)) (.node 4927442520 (.leaf 4921899840) (.leaf 5121436320))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5786557920 (.node 5453997120 (.node 5354228880 (.node 5290740000 (.leaf 5254460640) .empty) (.leaf 5417717760)) (.node 5587021440 (.leaf 5535289760) (.leaf 5781015240))) (.node 6079993920 (.node 5970444480 (.leaf 5897411520) (.leaf 5994408420)) (.node 6218886960 (.leaf 6207801600) (.leaf 6264236160))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5173168000 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6867380520 (.node 6697262880 (.node 6518191680 (.node 6430894470 (.leaf 6362996640) .empty) (.leaf 6634587960)) (.node 6768891360 (.leaf 6733077120) (.leaf 6804705600))) (.node 7138971840 (.node 6983776800 (.leaf 6932045120) (.leaf 7071074010)) (.node 7237732320 (.leaf 7183313280) (.leaf 7294166880))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7966678720 (.node 7682154480 (.node 7604556960 (.node 7507560060 (.leaf 7449361920) .empty) (.leaf 7645397760)) (.node 7720953240 (.leaf 7715410560) (.leaf 7914947040))) (.node 16347210880 (.node 8084250720 (.leaf 8047971360) (.leaf 8147739600)) (.node 16591760640 (.leaf 16528271760) (.leaf 16628040000))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7421974560 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6318655200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4138534400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17438279040 (.node 17168451300 (.node 16993856880 (.node 16955058120 (.leaf 16761064320) .empty) (.leaf 17071454400)) (.node 17363586240 (.leaf 17226649440) (.leaf 17381844480))) (.node 17799677280 (.node 17565256800 (.node 17537039520 (.leaf 17492698080) .empty) (.leaf 17692234560)) (.node 17835491520 (.leaf 17808630840) (.leaf 17871305760))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18448810380 (.node 18245116890 (.node 18157819680 (.node 18024795360 (.leaf 18002624640) .empty) (.leaf 18235417200)) (.node 18411775200 (.leaf 18357356160) (.leaf 18416478080))) (.node 18623404800 (.node 18538752960 (.leaf 18457124400) (.leaf 18556892640)) (.node 18778599840 (.leaf 18705566880) (.leaf 18815116320))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17907120000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19421550720 (.node 19088989920 (.node 18972593640 (.node 18959660720 (.leaf 18889453440) .empty) (.leaf 19039980960)) (.node 19321782480 (.leaf 19140721600) (.leaf 19385271360))) (.node 19787367600 (.node 19554575040 (.leaf 19502843360) (.leaf 19748568840)) (.node 19961962020 (.leaf 19864965120) (.leaf 20020160160))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20629002240 (.node 20385977040 (.node 20286208800 (.node 20175355200 (.leaf 20157096960) .empty) (.leaf 20358767520)) (.node 20593188000 (.leaf 20485745280) (.leaf 20602141560))) (.node 20818306080 (.node 20700630720 (.leaf 20664816480) (.leaf 20796135360)) (.node 20951330400 (.leaf 20847867040) (.leaf 21028927920))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20044664640 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18885296430 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 21572110560 (.node 21332263680 (.node 21242321100 (.node 21209988800 (.leaf 21205285920) .empty) (.leaf 21250635120)) (.node 21391049680 (.leaf 21350403360) (.leaf 21416915520))) (.node 21882500640 (.node 21678807150 (.leaf 21608627040) (.leaf 21682964160)) (.node 22115293200 (.leaf 21934232320) (.leaf 22178782080))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 23046463440 (.node 22813670880 (.node 22580878320 (.node 22542079560 (.leaf 22348085760) .empty) (.leaf 22755472740)) (.node 22950607680 (.leaf 22838175360) (.leaf 22968865920))) (.node 23179487760 (.node 23079719520 (.leaf 23060157120) (.leaf 23152278240)) (.node 23350884480 (.leaf 23279256000) (.leaf 23386698720))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 22215061440 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 23998796640 (.node 23641377760 (.node 23589646080 (.node 23458327200 (.leaf 23422512960) .empty) (.leaf 23611816800)) (.node 23822438640 (.leaf 23744841120) (.leaf 23842859040))) (.node 24125774400 (.node 24035831820 (.leaf 24003499520) (.leaf 24044145840)) (.node 24184560400 (.leaf 24143914080) (.leaf 24210426240))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 25112497410 (.node 24908803920 (.node 24676011360 (.node 24472317870 (.leaf 24402137760) .empty) (.leaf 24727743040)) (.node 25008572160 (.leaf 24972292800) (.leaf 25099270560))) (.node 25400254880 (.node 25335590280 (.leaf 25141596480) (.leaf 25374389040)) (.node 25548983460 (.leaf 25540669440) (.leaf 25607181600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 24365621280 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 23395652280 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 21150866880 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16709332640 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 26189163000 (.node 25972998480 (.node 25873230240 (.node 25853667840 (.leaf 25839974160) .empty) (.leaf 25945788960)) (.node 26144395200 (.leaf 26072766720) (.leaf 26180209440))) (.node 26434888480 (.node 26383156800 (.node 26251837920 (.leaf 26216023680) .empty) (.leaf 26405327520)) (.node 26615949360 (.leaf 26538351840) (.leaf 26636369760))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 27195648480 (.node 26978071120 (.node 26919285120 (.node 26837656560 (.leaf 26829342540) .empty) (.leaf 26937424800)) (.node 27042735720 (.leaf 27003936960) (.leaf 27159132000))) (.node 27521253760 (.node 27305197920 (.leaf 27265828590) (.leaf 27469522080)) (.node 27641053440 (.leaf 27624717120) (.leaf 27702314640))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 26797010240 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 28400692320 (.node 28167899760 (.node 27906008130 (.node 27892781280 (.leaf 27802082880) .empty) (.leaf 27935107200)) (.node 28334180160 (.leaf 28193765600) (.leaf 28342494180))) (.node 28666740960 (.node 28633484880 (.leaf 28555887360) (.leaf 28647178560)) (.node 28766509200 (.leaf 28739299680) (.leaf 28866277440))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 29409460080 (.node 29176667520 (.node 28982673720 (.node 28973720160 (.leaf 28937905920) .empty) (.leaf 29009534400)) (.node 29228399200 (.leaf 29198838240) (.leaf 29331862560))) (.node 29730935520 (.node 29622853260 (.leaf 29590520960) (.leaf 29712795840)) (.node 29836246440 (.leaf 29797447680) (.leaf 29952642720))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 28902091680 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 27765803520 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 30699518850 (.node 30559314240 (.node 30434564160 (.node 30418227840 (.leaf 30263032800) .empty) (.leaf 30495825360)) (.node 30686292000 (.leaf 30595593600) (.leaf 30695361840))) (.node 31127690880 (.node 30961410480 (.leaf 30728617920) (.leaf 30987276320)) (.node 31194203040 (.leaf 31136004900) (.leaf 31349398080))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 31731416640 (.node 31550238720 (.node 31460251680 (.node 31440689280 (.leaf 31439247840) .empty) (.leaf 31532810400)) (.node 31659788160 (.leaf 31560019920) (.leaf 31695602400))) (.node 31970178240 (.node 31776184440 (.leaf 31767230880) (.leaf 31803045120)) (.node 32021909920 (.leaf 31992348960) (.leaf 32202970800))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 31426995600 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 33056543520 (.node 32590958400 (.node 32506306560 (.node 32435763360 (.leaf 32416363980) .empty) (.leaf 32524446240)) (.node 32746153440 (.leaf 32629757160) (.leaf 32892219360))) (.node 33405732360 (.node 33289336080 (.leaf 33211738560) (.leaf 33389104320)) (.node 33479802720 (.leaf 33418665280) (.leaf 33488872560))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 34232758560 (.node 33987713760 (.node 33921201600 (.node 33754921200 (.leaf 33522128640) .empty) (.leaf 33929515620)) (.node 34142908800 (.leaf 34133209110) (.leaf 34220506320))) (.node 34453298880 (.node 34343749440 (.leaf 34326321120) (.leaf 34353530640)) (.node 34524927360 (.leaf 34489113120) (.leaf 34560741600))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 33493029570 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 32384031680 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 30098708640 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 35384469120 (.node 35229274080 (.node 35177542400 (.node 34996481520 (.leaf 34815420640) .empty) (.leaf 35209874700)) (.node 35299817280 (.leaf 35237442240) (.leaf 35317956960))) (.node 35850054240 (.node 35685730080 (.node 35539664160 (.leaf 35423267880) .empty) (.leaf 35795279520)) (.node 36182615040 (.leaf 36005249280) (.leaf 36212176000))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 36781224480 (.node 36490233780 (.node 36315639360 (.node 36286540290 (.leaf 36282383280) .empty) (.leaf 36382151520)) (.node 36703626960 (.leaf 36548431920) (.leaf 36714712320))) (.node 37014017040 (.node 36926719830 (.leaf 36884687840) (.leaf 36936419520)) (.node 37137260160 (.leaf 37119831840) (.leaf 37147041360))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 36273313440 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 37789992240 (.node 37427870480 (.node 37354252320 (.node 37318438080 (.leaf 37282623840) .empty) (.leaf 37363205880)) (.node 37608931360 (.leaf 37479602160) (.leaf 37712394720))) (.node 38030952960 (.node 38003385420 (.leaf 37971053120) (.leaf 38022784800)) (.node 38111467680 (.leaf 38093328000) (.leaf 38177979840))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 39066824160 (.node 38798760000 (.node 38588790240 (.node 38333174880 (.leaf 38220305760) .empty) (.leaf 38643564960)) (.node 39005686720 (.leaf 38976125760) (.leaf 39035636640))) (.node 39283744500 (.node 39075894000 (.leaf 39070351320) (.leaf 39175662240)) (.node 39508223040 (.leaf 39497137680) (.leaf 39574735200))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 38216778600 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 37246809600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 40111948800 (.node 39930770880 (.node 39807527760 (.node 39729930240 (.leaf 39720230550) .empty) (.leaf 39923924040)) (.node 40040320320 (.leaf 40004506080) (.leaf 40076134560))) (.node 40402442080 (.node 40221381200 (.leaf 40156716600) (.leaf 40273112880)) (.node 40583502960 (.leaf 40505905440) (.leaf 40622301720))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 41126685600 (.node 40971490560 (.node 40886838720 (.node 40816295520 (.leaf 40796896140) .empty) (.leaf 40904978400)) (.node 41010289320 (.leaf 41004746640) (.leaf 41013816480))) (.node 41769636480 (.node 41437075680 (.leaf 41382300960) (.leaf 41592270720)) (.node 41860334880 (.leaf 41829147360) (.leaf 41863862040))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 40764563840 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 42601038480 (.node 42301733760 (.node 42077255220 (.node 42057855840 (.leaf 41969172960) .empty) (.leaf 42290648400)) (.node 42471709280 (.leaf 42368245920) (.leaf 42513741270))) (.node 42869645280 (.node 42798016800 (.leaf 42717434760) (.leaf 42833831040)) (.node 42950227320 (.leaf 42905459520) (.leaf 43014891920))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 43698489120 (.node 43558074560 (.node 43299416160 (.node 43195952800 (.leaf 43153920810) .empty) (.leaf 43377013680)) (.node 43609806240 (.leaf 43590406860) (.leaf 43680349440))) (.node 43807327200 (.node 43798257360 (.leaf 43765001280) (.leaf 43803800040)) (.node 44175811680 (.leaf 43920196320) (.leaf 44230586400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 43066623600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 41869404720 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 39678198560 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 34569695160 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 25762376640 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 31 6 17445748320) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (31 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 41382300960 =
      [0, 2711348640, 3149546400, 7613686080, 8490081600, 12543410880, 12872059200, 19581962400, 19801061280, 23827003200, 23936552640, 25278533280, 28619791200, 29386637280, 29386637280, 46832385600, 47489682240, 55979763840, 56965708800, 62251469280, 62799216480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 31 6 41382300960 = 17445748320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 31 6 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 31 6 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 31 6 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 31 6 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 31 6 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 31 6 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 31 6 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 31 6 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 31 6 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 31 6 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 31 6 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 31 6 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 31 6 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 31 6 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 31 6 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 31 6 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 31 6 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 31 6 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 31 6 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 31 6 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 31 6 20 phases = true := by
  decide +kernel

theorem exactSample_31_6 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((17445748320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 31 6 (by decide) 17445748320 41382300960 phases ?_ phasesBound witnessGap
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
