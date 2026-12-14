import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 761866560 (.node 266048640 (.node 174594420 (.node 116396280 (.leaf 0) .empty) (.leaf 232792560)) (.node 465585120 (.leaf 310390080) (.leaf 620780160))) (.node 1396755360 (.node 997682400 (.leaf 931170240) (.leaf 1360941120)) (.node 1513151640 (.leaf 1454953500) (.leaf 1542250710))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2793510720 (.node 2327925600 (.node 1729316160 (.leaf 1707145440) (.leaf 1989318240)) (.node 2726998560 (.leaf 2361181680) (.leaf 2766123360))) (.node 3103900800 (.node 2957834880 (.leaf 2909907000) (.leaf 3092815440)) (.node 3259095840 (.leaf 3216769920) (.leaf 3366538560))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1629547920 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4456314720 (.node 4277563290 (.node 3724680960 (.node 3545609760 (.leaf 3491888400) .empty) (.leaf 4190266080)) (.node 4364860500 (.leaf 4306662360) (.leaf 4444221600))) (.node 5199033840 (.node 5121436320 (.leaf 4500656160) (.leaf 5187948480)) (.node 5372136000 (.leaf 5354228880) (.leaf 5551207200))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6518191680 (.node 5897411520 (.node 5671673280 (.leaf 5645219580) (.leaf 5703417720)) (.node 6052606560 (.leaf 5919582240) (.leaf 6179584320))) (.node 6983776800 (.node 6764677920 (.leaf 6595789200) (.leaf 6956389440)) (.node 7283081520 (.leaf 7100173080) (.leaf 7294166880))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5587021440 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3458632320 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8467829370 (.node 7682154480 (.node 7556804640 (.node 7449361920 (.leaf 7407036000) .empty) (.leaf 7648898400)) (.node 8014715280 (.leaf 7992544560) (.leaf 8380532160))) (.node 8846117280 (.node 8634487680 (.leaf 8496928440) (.leaf 8690922240)) (.node 9378214560 (.leaf 9311702400) (.leaf 9544494960))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10708457760 (.node 10087677600 (.node 9835485660 (.leaf 9777287520) (.leaf 9861939360)) (.node 10242872640 (.leaf 10109848320) (.leaf 10571520960))) (.node 11115844740 (.node 10841482080 (.leaf 10763232480) (.leaf 11089391040)) (.node 11203141950 (.leaf 11174042880) (.leaf 11290439160))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9562402080 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12824753760 (.node 11839164480 (.node 11567999520 (.leaf 11484432960) (.leaf 11639628000)) (.node 12204981360 (.leaf 12105213120) (.leaf 12570798240))) (.node 13501968480 (.node 12936615120 (.leaf 12881188320) (.leaf 13036383360)) (.node 13573596960 (.leaf 13568480640) (.leaf 13657163520))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14300114400 (.node 13967553600 (.node 13851157320 (.leaf 13752668160) (.leaf 13938454530)) (.node 14052205440 (.leaf 14025751740) (.leaf 14277943680))) (.node 15031748160 (.node 14761787040 (.leaf 14570075520) (.leaf 14898723840)) (.node 15279657120 (.leaf 15053918880) (.leaf 15306110820))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13734761040 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11406835440 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7377733440 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16507108800 (.node 15829894080 (.node 15758265600 (.node 15597101520 (.leaf 15579194400) .empty) (.leaf 15763381920)) (.node 16295479200 (.leaf 16179082920) (.leaf 16450674240))) (.node 17584791840 (.node 17126881200 (.leaf 16761064320) (.leaf 17492698080)) (.node 17734560480 (.leaf 17692234560) (.leaf 17763863040))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18623404800 (.node 18242471520 (.node 18128720610 (.leaf 18041423400) (.leaf 18157819680)) (.node 18490380480 (.leaf 18376918560) (.leaf 18568630080))) (.node 19438178760 (.node 19222014240 (.leaf 19088989920) (.leaf 19244184960)) (.node 19496376900 (.leaf 19469923200) (.leaf 19554575040))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17847429600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20697374880 (.node 20020160160 (.node 19942562640 (.leaf 19787367600) (.leaf 19953648000)) (.node 20640940320 (.leaf 20485745280) (.leaf 20685281760))) (.node 21317147280 (.node 20864033190 (.leaf 20834934120) (.leaf 20951330400)) (.node 21649708080 (.leaf 21339318000) (.leaf 21682964160))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 22414597920 (.node 22048781040 (.node 21924826560 (.leaf 21882500640) (.leaf 22037695680)) (.node 22348085760 (.leaf 22231689480) (.leaf 22375473120))) (.node 23152278240 (.node 22736073360 (.leaf 22567184640) (.leaf 22813670880)) (.node 23434451040 (.leaf 23412280320) (.leaf 23512048560))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 21775057920 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 19769460480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 24831206400 (.node 23977633680 (.node 23780655360 (.node 23744841120 (.leaf 23686642980) .empty) (.leaf 23959726560)) (.node 24210426240 (.leaf 24143914080) (.leaf 24676011360))) (.node 25025200200 (.node 24887640960 (.leaf 24875547840) (.leaf 24967002060)) (.node 25141596480 (.leaf 25054299270) (.leaf 25607181600))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 26305559280 (.node 26115092640 (.node 25965324000 (.leaf 25839974160) (.leaf 26072766720)) (.node 26227961760 (.leaf 26182316160) (.leaf 26239047120))) (.node 26604864000 (.node 26421955560 (.leaf 26374027680) (.leaf 26538351840)) (.node 27003936960 (.leaf 26970680880) (.leaf 27314327040))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 25786252800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 27970921440 (.node 27791850240 (.node 27702314640 (.leaf 27624717120) (.leaf 27789611850)) (.node 27876909060 (.leaf 27818710920) (.leaf 27935107200))) (.node 28711082400 (.node 28400692320 (.leaf 28334180160) (.leaf 28569996000)) (.node 29021472480 (.leaf 28866277440) (.leaf 29065813920))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 30107837760 (.node 29448258840 (.node 29215466280 (.leaf 29157268140) (.leaf 29331862560)) (.node 29976518880 (.leaf 29797447680) (.leaf 30030240240))) (.node 30495825360 (.node 30305358720 (.leaf 30180870720) (.leaf 30372582240)) (.node 30612221640 (.leaf 30524924430) (.leaf 30728617920))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 29099070000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 27342544320 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 23628444840 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15364308960 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 32590958400 (.node 31892580720 (.node 31526763840 (.node 31194203040 (.leaf 31160946960) .empty) (.leaf 31532810400)) (.node 32125373280 (.leaf 31982116320) (.leaf 32524446240))) (.node 33289336080 (.node 33056543520 (.leaf 32760262080) (.leaf 33256080000)) (.node 33987713760 (.leaf 33347534220) (.leaf 34166784960))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 35215165440 (.node 34715190510 (.node 34627893300 (.leaf 34220506320) (.leaf 34686091440)) (.node 34802487720 (.leaf 34719347520) (.leaf 34918884000))) (.node 35993311200 (.node 35717029920 (.leaf 35384469120) (.leaf 35850054240)) (.node 72631278720 (.leaf 36082846800) (.leaf 72810349920))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 34179425280 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 73446052680 (.node 73139189760 (.node 73014701760 (.leaf 72941668800) (.leaf 73096863840)) (.node 73252058880 (.leaf 73206413280) (.leaf 73329656400))) (.node 74028034080 (.node 73628961120 (.leaf 73562448960) (.leaf 73994778000)) (.node 74360594880 (.leaf 74338424160) (.leaf 74366641440))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 75594093120 (.node 74959204320 (.node 74815947360 (.leaf 74813708970) (.leaf 74842808040)) (.node 75358277280 (.leaf 74995018560) (.leaf 75424789440))) (.node 76181365260 (.node 76089911040 (.leaf 75890374560) (.leaf 76123167120)) (.node 77000616000 (.leaf 76821544800) (.leaf 77013256320))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 74726411760 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 72864071280 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 78185044080 (.node 77553178560 (.node 77519922480 (.node 77461724340 (.leaf 77204967840) .empty) (.leaf 77549021550)) (.node 77752715040 (.leaf 77636318760) (.leaf 78048996480))) (.node 78683885280 (.node 78550860960 (.leaf 78218300160) (.leaf 78556907520)) (.node 78916677840 (.leaf 78827142240) (.leaf 79006213440))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 80313433200 (.node 80080640640 (.node 79615055520 (.leaf 79282494720) (.leaf 79784359200)) (.node 80280177120 (.leaf 80197036920) (.leaf 80284334130))) (.node 81651990420 (.node 80820099360 (.leaf 80371631340) (.leaf 81011810880)) (.node 81743444640 (.leaf 81710188560) (.leaf 81942981120))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 79149470400 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 83805321600 (.node 83017408320 (.node 82524962520 (.leaf 82408566240) (.leaf 82874151360)) (.node 83466714240 (.leaf 83106943920) (.leaf 83472760800))) (.node 84503699280 (.node 84387303000 (.leaf 83838577680) (.leaf 84474600210)) (.node 84969284400 (.leaf 84818653920) (.leaf 85010365440))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 86288442240 (.node 85842256500 (.node 85667662080 (.leaf 85202076960) (.leaf 85784058360)) (.node 85933710720 (.leaf 85900454640) (.leaf 86133247200))) (.node 87028603200 (.node 86598832320 (.leaf 86429528640) (.leaf 86665344480)) (.node 87180813720 (.leaf 87064417440) (.leaf 87207674400))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 85023005760 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 82239262560 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 77054337360 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 88461172800 (.node 87685197600 (.node 87656980320 (.node 87374807520 (.leaf 87297210000) .empty) (.leaf 87663026880)) (.node 88028843760 (.leaf 87995587680) (.leaf 88394660640))) (.node 88760477520 (.node 88625496960 (.leaf 88577569080) (.leaf 88693965360)) (.node 88817208480 (.leaf 88771562880) (.leaf 88884432000))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 90032522580 (.node 89213271840 (.node 89081952960 (.leaf 89034200640) (.leaf 89159550480)) (.node 89857928160 (.leaf 89392343040) (.leaf 89974324440))) (.node 90168318240 (.node 90111883680 (.leaf 90090720720) (.leaf 90123976800)) (.node 90619794720 (.leaf 90323513280) (.leaf 90789098400))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 88926757920 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 91565073600 (.node 91312881660 (.node 91218869280 (.leaf 91021890960) (.leaf 91254683520)) (.node 91400178870 (.leaf 91371079800) (.leaf 91487476080))) (.node 92584926720 (.node 91847246400 (.leaf 91587244320) (.leaf 92185853760)) (.node 92651438880 (.leaf 92624051520) (.leaf 92767835160))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 93582609120 (.node 93117024000 (.node 92961828960 (.leaf 92950743600) (.leaf 93074698080)) (.node 93316560480 (.leaf 93224466720) (.leaf 93349816560))) (.node 94164590520 (.node 94048194240 (.leaf 93660206640) (.leaf 94135491450)) (.node 94302149760 (.leaf 94222788660) (.leaf 94314242880))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 92815763040 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 90855610560 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 95503147740 (.node 95212157040 (.node 95045876640 (.node 94979364480 (.leaf 94513779360) .empty) (.leaf 95056962000)) (.node 95409135360 (.leaf 95230064160) (.leaf 95444949600))) (.node 95777510400 (.node 95561345880 (.leaf 95529601440) (.leaf 95755339680)) (.node 95910534720 (.leaf 95794138440) (.leaf 96376119840))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 97152095040 (.node 96841704960 (.node 96509144160 (.leaf 96453717360) (.leaf 96622606080)) (.node 96958101240 (.leaf 96870804030) (.leaf 97141009680))) (.node 97414732800 (.node 97264964160 (.leaf 97235661600) (.leaf 97307290080)) (.node 97872643440 (.leaf 97506826560) (.leaf 98238460320))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 96430894560 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 99635215680 (.node 99236142720 (.node 98704045440 (.leaf 98548850400) (.leaf 99169630560)) (.node 99402423120 (.leaf 99241259040) (.leaf 99420330240))) (.node 99967776480 (.node 99719867520 (.leaf 99693413820) (.leaf 99945605760)) (.node 100429449120 (.leaf 100100800800) (.leaf 100566385920))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 101342361120 (.node 101031971040 (.node 100947319200 (.leaf 100699410240) (.leaf 100973772900)) (.node 101148367320 (.leaf 101061070110) (.leaf 101264763600))) (.node 102062909520 (.node 101497556160 (.leaf 101425927680) (.leaf 101963141280)) (.node 102174770880 (.leaf 102118336320) (.leaf 102428726400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 100621160640 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 98492415840 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 94358584320 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 87209912790 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 30795130080 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 57 92 28866277440) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (92 * (maximumGapScale / 10) : ℕ) 34220506320 =
      [0, 8380532160, 37246809600, 37246809600, 37945187280, 49119230160, 51214363200, 73562448960, 77054337360, 80313433200, 80546225760, 84038114160, 85202076960, 87995587680, 89625135600, 100100800800, 102661518960, 108248540400, 110576466000, 111274843680, 128734285680] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 92 34220506320 = 28866277440 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 57 92 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 57 92 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 57 92 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 57 92 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 57 92 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 57 92 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 57 92 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 57 92 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 57 92 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 57 92 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 57 92 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 57 92 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 57 92 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 57 92 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 57 92 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 57 92 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 57 92 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 57 92 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 57 92 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 57 92 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 57 92 20 phases = true := by
  decide +kernel

theorem exactSample_57_92 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((92 : ℕ) : ℝ)/10) =
      ((28866277440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 57 92 (by decide) 28866277440 34220506320 phases ?_ phasesBound witnessGap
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
