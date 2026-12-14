import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 465585120 (.node 155195040 (.node 71628480 (.node 49008960 (.leaf 0) .empty) (.leaf 99768240)) (.node 310390080 (.leaf 258658400) (.leaf 362121760))) (.node 629909280 (.node 523783260 (.leaf 507911040) (.leaf 550236960)) (.node 716284800 (.leaf 712071360) (.leaf 731633760))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1263731040 (.node 997682400 (.node 876395520 (.node 794233440 (.leaf 785674890) .empty) (.leaf 931170240)) (.node 1086365280 (.leaf 1047566520) (.leaf 1163962800))) (.node 1425854430 (.node 1370889520 (.leaf 1360941120) (.leaf 1396755360)) (.node 1529779680 (.leaf 1474352880) (.leaf 1551950400))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 737176440 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2017535520 (.node 1795828320 (.node 1735362720 (.node 1693036800 (.leaf 1687746060) .empty) (.leaf 1788827040)) (.node 1901139240 (.leaf 1862340480) (.leaf 2005597440))) (.node 2276193920 (.node 2095133040 (.leaf 2061876960) (.leaf 2172730560)) (.node 4722363360 (.leaf 2327925600) (.leaf 4772247480))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5375391840 (.node 5199033840 (.node 5088180240 (.leaf 5005040040) (.leaf 5121436320)) (.node 5302497200 (.leaf 5254460640) (.leaf 5333065920))) (.node 5509423920 (.node 5417717760 (.leaf 5412427020) (.leaf 5479578720)) (.node 5620277520 (.leaf 5587021440) (.leaf 5674318650))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4834922400 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1629547920 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6311264960 (.node 6124235040 (.node 6052606560 (.node 5936210280 (.leaf 5786557920) .empty) (.leaf 6104338240)) (.node 6207801600 (.leaf 6152374800) (.leaf 6259533280))) (.node 6560517600 (.node 6414728320 (.leaf 6362996640) (.leaf 6518191680)) (.node 6602843520 (.leaf 6576389820) (.leaf 6673386720))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7138971840 (.node 6983776800 (.node 6789783000 (.node 6768891360 (.leaf 6750984240) .empty) (.leaf 6929002080)) (.node 7050288960 (.leaf 7011164160) (.leaf 7093326240))) (.node 7413547680 (.node 7216569360 (.leaf 7175488320) (.leaf 7320032720)) (.node 7449361920 (.leaf 7424857440) (.leaf 7478460990))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6684472080 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 7914947040 (.node 7748666640 (.node 7682154480 (.node 7643355720 (.leaf 7582386240) .empty) (.leaf 7740352620)) (.node 7830295200 (.leaf 7787969280) (.leaf 7856748900))) (.node 8118640530 (.node 8070142080 (.leaf 8058204000) (.leaf 8114483520)) (.node 8147739600 (.leaf 8121873760) (.leaf 8225337120))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 8613324720 (.node 8432263840 (.node 8328800480 (.leaf 8308903680) (.leaf 8380532160)) (.node 8503054560 (.leaf 8496928440) (.leaf 8535727200))) (.node 8807318520 (.node 8690922240 (.leaf 8646580800) (.leaf 8702860320)) (.node 8912629440 (.leaf 8846117280) (.leaf 8953560000))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8277068800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7526959440 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5685039360 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 9544494960 (.node 9178678080 (.node 9057746880 (.node 9020711700 (.leaf 9015420960) .empty) (.leaf 9156507360)) (.node 9311702400 (.leaf 9234104880) (.leaf 9444726720))) (.node 9777287520 (.node 9660891240 (.leaf 9598216320) (.leaf 9710775360)) (.node 9976824000 (.leaf 9922782870) (.leaf 10078548480))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 10325034720 (.node 10242872640 (.node 10184674500 (.node 10160710560 (.leaf 10139409280) .empty) (.leaf 10200546720)) (.node 10294604320 (.leaf 10285198560) (.leaf 10301070780))) (.node 10449799360 (.node 10359268920 (.leaf 10346336000) (.leaf 10398067680)) (.node 10553262720 (.leaf 10508921280) (.leaf 10562962410))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 10087677600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 11321069760 (.node 11041018560 (.node 10887528960 (.node 10824854040 (.leaf 10774969920) .empty) (.leaf 10941250320)) (.node 11251640400 (.leaf 11174042880) (.leaf 11307067200))) (.node 11532185280 (.node 11465033580 (.leaf 11427998400) (.leaf 11470324320)) (.node 11639628000 (.leaf 11573115840) (.leaf 11678426760))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 12176841600 (.node 11988816840 (.node 11872420560 (.leaf 11839164480) (.leaf 11950018080)) (.node 12105213120 (.leaf 12053481440) (.leaf 12156944800))) (.node 12338005680 (.node 12208676480 (.leaf 12204981360) (.leaf 12260408160)) (.node 12367104750 (.leaf 12363871520) (.leaf 12371261760))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 11794823040 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 10708457760 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 12821497920 (.node 12697776000 (.node 12628996380 (.node 12570798240 (.leaf 12427541280) .empty) (.leaf 12655450080)) (.node 12737078640 (.leaf 12725993280) (.leaf 12803590800))) (.node 13060887840 (.node 12903359040 (.leaf 12842389560) (.leaf 13036383360)) (.node 13228094880 (.leaf 13072197600) (.leaf 13269175920))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 13734761040 (.node 13474581120 (.node 13392419040 (.leaf 13346773440) (.leaf 13435456320)) (.node 13695962280 (.leaf 13501968480) (.leaf 13716853920))) (.node 13882901760 (.node 13812358560 (.leaf 13801273200) (.leaf 13840575840)) (.node 13925227680 (.leaf 13909355460) (.leaf 13967553600))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 13310256960 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 14333370480 (.node 14174480320 (.node 14167090080 (.node 14139084960 (.leaf 14122748640) .empty) (.leaf 14171247090)) (.node 14226212000 (.leaf 14200346160) (.leaf 14277943680))) (.node 14549535000 (.node 14381407040 (.leaf 14361510240) (.leaf 14433138720)) (.node 14811426630 (.leaf 14699187360) (.leaf 14859925080))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 15183248080 (.node 15068027520 (.node 14976321360 (.leaf 14898723840) (.leaf 15006166560)) (.node 15110353440 (.leaf 15073318260) (.leaf 15152679360))) (.node 15397565040 (.node 15286711440 (.leaf 15231284640) (.leaf 15364308960)) (.node 15713497800 (.leaf 15650822880) (.leaf 15763381920))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 14865467760 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 14071016960 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 12415603200 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 8973095040 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 16337805120 (.node 16140284160 (.node 16029430560 (.node 15985089120 (.leaf 15878903040) .empty) (.leaf 16088552480)) (.node 16243747520 (.leaf 16192015840) (.leaf 16295479200))) (.node 16450674240 (.node 16377641280 (.leaf 16353677340) (.leaf 16398942560)) (.node 16541965440 (.leaf 16459803360) (.leaf 16546178880))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 16957100160 (.node 16827576480 (.node 16624127520 (.node 16615568970 (.leaf 16567070520) .empty) (.leaf 16761064320)) (.node 16916259360 (.leaf 16877460600) (.leaf 16940135520))) (.node 17200783600 (.node 17093625120 (.leaf 16993856880) (.leaf 17190835200)) (.node 17255748510 (.leaf 17226649440) (.leaf 17304246960))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 16561527840 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 17835491520 (.node 17565256800 (.node 17517640140 (.node 17459442000 (.leaf 17381844480) .empty) (.leaf 17522930880)) (.node 17692234560 (.leaf 17625722400) (.leaf 17731033320))) (.node 18002624640 (.node 17891771040 (.leaf 17847429600) (.leaf 17925027120)) (.node 18157819680 (.leaf 18106088000) (.leaf 18209551360))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 18708056640 (.node 18584606040 (.node 18423868320 (.leaf 18390612240) (.leaf 18480147840)) (.node 18689916960 (.leaf 18623404800) (.leaf 18696918240))) (.node 18856197360 (.node 18792708480 (.leaf 18750382560) (.leaf 18797999220)) (.node 18955965600 (.leaf 18933794880) (.leaf 19011392400))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 18313014720 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 17359673760 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 19527187680 (.node 19321782480 (.node 19218319120 (.node 19124804160 (.leaf 19088989920) .empty) (.leaf 19222014240)) (.node 19438178760 (.leaf 19399380000) (.leaf 19488062880))) (.node 19748568840 (.node 19609349760 (.leaf 19554575040) (.leaf 19691511840)) (.node 19773673920 (.leaf 19769460480) (.leaf 19775115360))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 20330550240 (.node 20020160160 (.node 19961962020 (.node 19935508320 (.leaf 19864965120) .empty) (.leaf 19977834240)) (.node 20175355200 (.leaf 20123623520) (.leaf 20227086880))) (.node 20552257440 (.node 20414116800 (.leaf 20385977040) (.leaf 20485745280)) (.node 20664816480 (.leaf 20602141560) (.leaf 20864033190))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 19853879760 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 21205285920 (.node 21084354720 (.node 21058773120 (.node 21028927920 (.leaf 20951330400) .empty) (.leaf 21067726680)) (.node 21132391280 (.leaf 21125924820) (.leaf 21162960000))) (.node 21416915520 (.node 21309472800 (.leaf 21242321100) (.leaf 21339318000)) (.node 21504212730 (.leaf 21450171600) (.leaf 21514933440))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 22244622400 (.node 21982268880 (.node 21882500640 (.leaf 21815988480) (.leaf 21954129120)) (.node 22141159040 (.leaf 22037695680) (.leaf 22192890720))) (.node 22432737600 (.node 22390411680 (.leaf 22348085760) (.leaf 22406283900)) (.node 22514366160 (.leaf 22503280800) (.leaf 22580878320))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 21766104360 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 20918074320 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 19059890850 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 22930067160 (.node 22813670880 (.node 22676734080 (.node 22619677080 (.leaf 22598785440) .empty) (.leaf 22758896160)) (.node 22880183040 (.leaf 22841058240) (.leaf 22923220320))) (.node 23243441760 (.node 23046463440 (.leaf 22968865920) (.leaf 23149926800)) (.node 23308355070 (.leaf 23279256000) (.leaf 23356853520))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 23744841120 (.node 23617863360 (.node 23570246700 (.node 23512048560 (.leaf 23434451040) .empty) (.leaf 23575537440)) (.node 23678328960 (.leaf 23660189280) (.leaf 23686642980))) (.node 23944377600 (.node 23888098080 (.leaf 23783639880) (.leaf 23900036160)) (.node 23951767840 (.leaf 23948534610) (.leaf 23977633680))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 23412280320 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 24520816320 (.node 24332948640 (.node 24210426240 (.node 24158694560 (.leaf 24106962880) .empty) (.leaf 24262157920)) (.node 24443218800 (.leaf 24365621280) (.leaf 24476474880))) (.node 24742523520 (.node 24637212600 (.leaf 24532754400) (.leaf 24676011360)) (.node 24802989120 (.leaf 24783454080) (.leaf 24845315040))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 25177410720 (.node 25008572160 (.node 24908803920 (.leaf 24887640960) (.leaf 24986401440)) (.node 25141596480 (.leaf 25063998960) (.leaf 25167462320))) (.node 25428110400 (.node 25374389040 (.leaf 25274620800) (.leaf 25411145760)) (.node 25540669440 (.leaf 25490785320) (.leaf 25607181600))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 24850605780 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 24055231200 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 26072766720 (.node 25969303360 (.node 25908442560 (.node 25826280480 (.leaf 25806718080) .empty) (.leaf 25917571680)) (.node 26014568580 (.leaf 25990604640) (.leaf 26030440800))) (.node 26279693440 (.node 26176230080 (.leaf 26124498400) (.leaf 26227961760)) (.node 26383156800 (.leaf 26338815360) (.leaf 26421955560))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 27150963840 (.node 26870912640 (.node 26654748120 (.leaf 26604864000) (.leaf 26717423040)) (.node 27081534480 (.leaf 27003936960) (.leaf 27136961280))) (.node 27362079360 (.node 27294927660 (.leaf 27257892480) (.leaf 27300218400)) (.node 27502778160 (.leaf 27469522080) (.leaf 27508320840))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 26538351840 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 28142033920 (.node 27986838880 (.node 27818710920 (.node 27669058560 (.leaf 27624717120) .empty) (.leaf 27935107200)) (.node 28034875440 (.leaf 28006735680) (.leaf 28090302240))) (.node 28201155840 (.node 28193765600 (.leaf 28167899760) (.leaf 28196998830)) (.node 28245497280 (.leaf 28229160960) (.leaf 28297228960))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 28651392000 (.node 28527670080 (.node 28458890460 (.leaf 28443018240) (.leaf 28485344160)) (.node 28566972720 (.leaf 28555887360) (.leaf 28633484880))) (.node 28902091680 (.node 28733253120 (.leaf 28672283640) (.leaf 28866277440)) (.node 29057988960 (.leaf 28975826880) (.leaf 29099070000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 28400692320 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 27556819290 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 25752676950 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 22593130560 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 15829894080 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 23 34 11174042880) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (23 * maximumGapScale : ℕ) 21
      (34 * (maximumGapScale / 10) : ℕ) 10242872640 =
      [0, 0, 465585120, 465585120, 1396755360, 1396755360, 2327925600, 5121436320, 5121436320, 16295479200, 16295479200, 18623404800, 18623404800, 22348085760, 22348085760, 28400692320, 28400692320, 35384469120, 35384469120, 46558512000, 46558512000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 23 34 10242872640 = 11174042880 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 23 34 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 23 34 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 23 34 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 23 34 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 23 34 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 23 34 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 23 34 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 23 34 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 23 34 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 23 34 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 23 34 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 23 34 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 23 34 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 23 34 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 23 34 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 23 34 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 23 34 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 23 34 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 23 34 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 23 34 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 23 34 20 phases = true := by
  decide +kernel

theorem exactSample_23_34 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((34 : ℕ) : ℝ)/10) =
      ((11174042880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 23 34 (by decide) 11174042880 10242872640 phases ?_ phasesBound witnessGap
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
