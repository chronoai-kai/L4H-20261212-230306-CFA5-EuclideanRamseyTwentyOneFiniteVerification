import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 399072960 (.node 343062720 (.node 169303680 (.node 107442720 (.leaf 0) .empty) (.leaf 232792560)) (.node 365816880 (.leaf 362121760) (.leaf 387987600))) (.node 581981400 (.node 465585120 (.leaf 413853440) (.leaf 492972480)) (.node 756575820 (.leaf 669278610) (.leaf 775975200))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1319157840 (.node 1163962800 (.node 931170240 (.node 864658080 (.leaf 859541760) .empty) (.leaf 1038612960)) (.node 1293292000 (.leaf 1263731040) (.leaf 1296987120))) (.node 1424142720 (.node 1345023680 (.leaf 1330243200) (.leaf 1396755360)) (.node 1600448850 (.leaf 1513151640) (.leaf 1687746060))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 804192480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2250328080 (.node 2172730560 (.node 1862340480 (.node 1795828320 (.leaf 1790712000) .empty) (.leaf 1969783200)) (.node 2224462240 (.leaf 2194901280) (.leaf 2228157360))) (.node 2355312960 (.node 2276193920 (.leaf 2261413440) (.leaf 2327925600)) (.node 2444321880 (.leaf 2370251520) (.leaf 2474952480))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3126071520 (.node 2793510720 (.node 2690047360 (.node 2666532960 (.leaf 2618916300) .empty) (.leaf 2721882240)) (.node 2985222240 (.leaf 2900953440) (.leaf 3103900800))) (.node 3192583680 (.node 3159327600 (.leaf 3155632480) (.leaf 3181498320)) (.node 3301421760 (.leaf 3259095840) (.leaf 3375492120))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2531619090 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1735362720 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 3879876000 (.node 3597703200 (.node 3550086540 (.node 3491888400 (.leaf 3462789330) .empty) (.leaf 3569485920)) (.node 3653052480 (.leaf 3621217600) (.leaf 3724680960))) (.node 4086802720 (.node 4035071040 (.leaf 3916392480) (.leaf 4057241760)) (.node 4112668560 (.leaf 4090497840) (.leaf 4123753920))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 4655851200 (.node 4522826880 (.node 4423058640 (.node 4306662360 (.leaf 4232592000) .empty) (.leaf 4500656160)) (.node 4552387840 (.leaf 4528873440) (.leaf 4584222720))) (.node 4988412000 (.node 4847562720 (.leaf 4811046240) (.leaf 4966241280)) (.node 5021668080 (.leaf 5017972960) (.leaf 5043838800))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4190266080 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 5515392960 (.node 5354228880 (.node 5237832600 (.node 5163762240 (.leaf 5121436320) .empty) (.leaf 5336321760)) (.node 5453997120 (.leaf 5431826400) (.leaf 5460043680))) (.node 5778732960 (.node 5587021440 (.leaf 5538012480) (.leaf 5742216480)) (.node 5919582240 (.leaf 5897411520) (.leaf 5923277360))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 6362996640 (.node 6094932480 (.node 5975009040 (.leaf 5952838320) (.leaf 6052606560)) (.node 6267492000 (.leaf 6169002840) (.leaf 6285399120))) (.node 6469182720 (.node 6408642240 (.leaf 6385167360) (.leaf 6446563200)) (.node 6673386720 (.leaf 6518191680) (.leaf 6828581760))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 5949143200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 5054924160 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3406122720 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 7198662240 (.node 6983776800 (.node 6906179280 (.node 6880313440 (.leaf 6854447600) .empty) (.leaf 6925578660)) (.node 7026102720 (.leaf 7012875870) (.leaf 7100173080))) (.node 7339812480 (.node 7294166880 (.leaf 7216569360) (.leaf 7316337600)) (.node 7449361920 (.leaf 7377733440) (.leaf 7604556960))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 8031343320 (.node 7856748900 (.node 7785617840 (.node 7781922720 (.leaf 7759752000) .empty) (.leaf 7811483680)) (.node 7944046110 (.leaf 7914947040) (.leaf 7957272960))) (.node 8247507840 (.node 8147739600 (.leaf 8129832480) (.leaf 8225337120)) (.node 8380532160 (.leaf 8270982720) (.leaf 8535727200))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 7660991520 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 8888443200 (.node 8742653920 (.node 8690922240 (.node 8679836880 (.leaf 8601072480) .empty) (.leaf 8713092960)) (.node 8846117280 (.leaf 8787919140) (.leaf 8875216350))) (.node 9156507360 (.node 9061002720 (.leaf 8962513560) (.leaf 9078909840)) (.node 9202152960 (.leaf 9178678080) (.leaf 9311702400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 9813101760 (.node 9644263200 (.node 9611007120 (.node 9577751040 (.leaf 9532242720) .empty) (.leaf 9622092480)) (.node 9777287520 (.leaf 9719089380) (.leaf 9806386590))) (.node 9992172960 (.node 9832062240 (.leaf 9819613440) (.leaf 9893683800)) (.node 10087677600 (.leaf 10010080080) (.leaf 10109848320))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 9523332000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 8592161760 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 10744272000 (.node 10575433440 (.node 10542177360 (.node 10508921280 (.leaf 10454502240) .empty) (.leaf 10553262720)) (.node 10708457760 (.leaf 10650259620) (.leaf 10737556830))) (.node 10923343200 (.node 10763232480 (.leaf 10750783680) (.leaf 10824854040)) (.node 11018847840 (.leaf 10941250320) (.leaf 11057646600))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 11581429860 (.node 11440091520 (.node 11406835440 (.node 11385672480 (.leaf 11212841640) .empty) (.leaf 11432701280)) (.node 11484432960 (.leaf 11473347600) (.leaf 11506603680))) (.node 11694402720 (.node 11664132480 (.leaf 11639628000) (.leaf 11675442240)) (.node 11854513440 (.leaf 11756024280) (.leaf 11872420560))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 11174042880 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 12415603200 (.node 12363871520 (.node 12316842720 (.node 12144011880 (.leaf 12105213120) .empty) (.leaf 12338005680)) (.node 12389737360 (.leaf 12371261760) (.leaf 12404517840))) (.node 12595302720 (.node 12512600100 (.leaf 12437773920) (.leaf 12570798240)) (.node 12625572960 (.leaf 12606612480) (.leaf 12687194520))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 13269175920 (.node 13036383360 (.node 12881188320 (.leaf 12836846880) (.leaf 12951731520)) (.node 13248012960 (.leaf 13075182120) (.leaf 13255482240))) (.node 13335688080 (.node 13302432000 (.leaf 13295041760) (.leaf 13320907600)) (.node 13368944160 (.leaf 13346773440) (.leaf 13443770340))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 12803590800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 11950018080 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 10242872640 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 6850752480 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 14200346160 (.node 13967553600 (.node 13812358560 (.node 13768017120 (.leaf 13537782720) .empty) (.leaf 13882901760)) (.node 14179183200 (.leaf 14006352360) (.leaf 14186652480))) (.node 14266858320 (.node 14233602240 (.leaf 14226212000) (.leaf 14252077840)) (.node 14287643370 (.leaf 14277943680) (.leaf 14289881760))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 15110353440 (.node 14743528800 (.node 14699187360 (.node 14468952960 (.leaf 14433138720) .empty) (.leaf 14727192480)) (.node 14898723840 (.leaf 14814072000) (.leaf 14937522600))) (.node 15164772480 (.node 15131516400 (.leaf 15117822720) (.leaf 15157382240)) (.node 15218813610 (.leaf 15209113920) (.leaf 15221052000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 14374940580 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 15829894080 (.node 15630357600 (.node 15519504000 (.node 15400123200 (.leaf 15364308960) .empty) (.leaf 15622967360)) (.node 15674699040 (.leaf 15658362720) (.leaf 15745242240))) (.node 16062686640 (.node 16041523680 (.leaf 15868692840) (.leaf 16048992960)) (.node 16095942720 (.leaf 16088552480) (.leaf 16140284160))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 16676412480 (.node 16450674240 (.node 16295479200 (.node 16237281060 (.leaf 16152222240) .empty) (.leaf 16331293440)) (.node 16561527840 (.leaf 16554137600) (.leaf 16605869280))) (.node 16877460600 (.node 16761064320 (.leaf 16678902240) (.leaf 16799863080)) (.node 17019722720 (.leaf 16993856880) (.leaf 17027112960))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 16149983850 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 15306110820 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 17610072480 (.node 17381844480 (.node 17168451300 (.node 17083392480 (.leaf 17081154090) .empty) (.leaf 17226649440)) (.node 17492698080 (.leaf 17485307840) (.leaf 17607582720))) (.node 17891771040 (.node 17731033320 (.leaf 17692234560) (.leaf 17790252480)) (.node 17925027120 (.leaf 17899161280) (.leaf 17950892960))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 18538752960 (.node 18157819680 (.node 18014562720 (.node 18012324330 (.leaf 18002624640) .empty) (.leaf 18099621540)) (.node 18313014720 (.leaf 18242471520) (.leaf 18423868320))) (.node 18721422720 (.node 18623404800 (.leaf 18541242720) (.leaf 18662203560)) (.node 18822941280 (.leaf 18766661760) (.leaf 18830331520))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 17958283200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 19472412960 (.node 19173641760 (.node 18945732960 (.node 18889453440 (.leaf 18882063200) .empty) (.leaf 19088989920)) (.node 19399380000 (.leaf 19244184960) (.leaf 19469923200))) (.node 19761501760 (.node 19697832000 (.leaf 19554575040) (.leaf 19754111520)) (.node 39641247360 (.leaf 19787367600) (.leaf 39701712960))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 40117917840 (.node 40012932960 (.node 39836626830 (.leaf 39749329620) (.leaf 39923924040)) (.node 40092052000 (.leaf 40040320320) (.leaf 40106832480))) (.node 40273112880 (.node 40156716600 (.leaf 40143783680) (.leaf 40162842720)) (.node 40336601760 (.leaf 40311911640) (.leaf 40398462720))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 39729930240 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 18856197360 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 17071454400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 41038002720 (.node 40680499860 (.node 40642842240 (.node 40632883200 (.leaf 40572417600) .empty) (.leaf 40661100480)) (.node 40971490560 (.leaf 40855094280) (.leaf 41023222240))) (.node 41204283120 (.node 41074953920 (.leaf 41049088080) (.leaf 41150561760)) (.node 41267772000 (.leaf 41243081880) (.leaf 41329632960))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 41935916880 (.node 41592270720 (.node 41564053440 (.node 41503587840 (.leaf 41488807360) .empty) (.leaf 41574012480)) (.node 41786264520 (.leaf 41611670100) (.leaf 41902660800))) (.node 42081732000 (.node 41969172960 (.leaf 41954392480) (.leaf 41980258320)) (.node 42174252120 (.leaf 42135453360) (.leaf 42198942240))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 41437075680 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 42678636000 (.node 42495223680 (.node 42419977600 (.node 42368245920 (.leaf 42294732480) .empty) (.leaf 42434758080)) (.node 42523440960 (.leaf 42505182720) (.leaf 42542840340))) (.node 42900343200 (.node 42867087120 (.leaf 42833831040) (.leaf 42885562720)) (.node 43012902240 (.leaf 42911428560) (.leaf 43066623600))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 43436352960 (.node 43299416160 (.node 43191973440 (.leaf 43130112480) (.leaf 43225902720)) (.node 43365928320 (.leaf 43351147840) (.leaf 43386713370))) (.node 43765001280 (.node 43474010580 (.leaf 43454611200) (.leaf 43609806240)) (.node 43816732960 (.leaf 43798257360) (.leaf 43831513440))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 43105422360 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 42260803200 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 44540976480 (.node 44066262240 (.node 44036592600 (.node 43997793840 (.leaf 43944072480) .empty) (.leaf 44061282720)) (.node 44317883610 (.leaf 44230586400) (.leaf 44405180820))) (.node 44747903200 (.node 44722037360 (.leaf 44696171520) (.leaf 44729427600)) (.node 44773769040 (.leaf 44762683680) (.leaf 44875242720))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 45627341760 (.node 45249053850 (.node 44997432480 (.node 44992452960 (.leaf 44967762840) .empty) (.leaf 45161756640)) (.node 45357792480 (.leaf 45336351060) (.leaf 45472146720))) (.node 45693853920 (.node 45660597840 (.leaf 45653207600) (.leaf 45679073440)) (.node 45806412960 (.leaf 45704939280) (.leaf 45860134320))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 44928964080 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 46558512000 (.node 46180224090 (.node 45976530600 (.node 45928602720 (.leaf 45923623200) .empty) (.leaf 46092926880)) (.node 46288962720 (.leaf 46267521300) (.leaf 46403316960))) (.node 46625024160 (.node 46591768080 (.leaf 46584377840) (.leaf 46610243680)) (.node 46791304560 (.leaf 46737583200) (.leaf 46830103320))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 47541413920 (.node 47198691540 (.node 47024097120 (.leaf 46859772960) (.leaf 47111394330)) (.node 47489682240 (.leaf 47334487200) (.leaf 47522938320))) (.node 47785963680 (.node 47722474800 (.leaf 47668753440) (.leaf 47761273560)) (.node 48420852480 (.leaf 47955267360) (.leaf 48886437600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 46854793440 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 45898933080 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 43842598800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 40505905440 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 13501968480 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 25 2 12803590800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (25 * maximumGapScale : ℕ) 21
      (2 * (maximumGapScale / 10) : ℕ) 19787367600 =
      [0, 0, 5819814000, 5819814000, 13269175920, 13269175920, 16761064320, 16761064320, 16993856880, 16993856880, 29797447680, 29797447680, 37945187280, 37945187280, 39109150080, 39109150080, 44696171520, 44696171520, 46558512000, 52843911120, 52843911120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 25 2 19787367600 = 12803590800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 25 2 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 25 2 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 25 2 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 25 2 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 25 2 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 25 2 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 25 2 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 25 2 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 25 2 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 25 2 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 25 2 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 25 2 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 25 2 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 25 2 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 25 2 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 25 2 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 25 2 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 25 2 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 25 2 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 25 2 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 25 2 20 phases = true := by
  decide +kernel

theorem exactSample_25_2 :
    ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((12803590800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 25 2 (by decide) 12803590800 19787367600 phases ?_ phasesBound witnessGap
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
