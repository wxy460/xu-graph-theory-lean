import XuGraph.Chapter04.LevelBoundary
import XuGraph.Chapter04.LevelTwelve
import XuGraph.Chapter04.TileSections

namespace Xu.Tiling
open LevelSearch Template

namespace Twelve

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000

def examples : Fin 67 → Template 12 := fun i =>
  #v[⟨81,80,fun i => #v[⟨0,0,22⟩,⟨0,22,21⟩,⟨0,43,37⟩,⟨21,22,1⟩,⟨21,23,11⟩,⟨21,34,9⟩,⟨22,0,23⟩,⟨30,34,2⟩,⟨30,36,7⟩,⟨32,23,13⟩,⟨37,36,44⟩,⟨45,0,36⟩][i]⟩,
     ⟨99,96,fun i => #v[⟨0,0,31⟩,⟨0,31,21⟩,⟨0,52,44⟩,⟨21,31,10⟩,⟨21,41,11⟩,⟨31,0,27⟩,⟨31,27,13⟩,⟨31,40,1⟩,⟨32,40,12⟩,⟨44,27,14⟩,⟨44,41,55⟩,⟨58,0,41⟩][i]⟩,
     ⟨106,99,fun i => #v[⟨0,0,23⟩,⟨0,23,28⟩,⟨0,51,48⟩,⟨23,0,18⟩,⟨23,18,5⟩,⟨28,18,13⟩,⟨28,31,20⟩,⟨41,0,24⟩,⟨41,24,7⟩,⟨48,24,17⟩,⟨48,41,58⟩,⟨65,0,41⟩][i]⟩,
     ⟨106,105,fun i => #v[⟨0,0,31⟩,⟨0,31,28⟩,⟨0,59,46⟩,⟨28,31,3⟩,⟨28,34,7⟩,⟨28,41,18⟩,⟨31,0,30⟩,⟨31,30,4⟩,⟨35,30,11⟩,⟨46,30,15⟩,⟨46,45,60⟩,⟨61,0,45⟩][i]⟩,
     ⟨112,99,fun i => #v[⟨0,0,29⟩,⟨0,29,31⟩,⟨0,60,39⟩,⟨29,0,27⟩,⟨29,27,2⟩,⟨31,27,25⟩,⟨31,52,8⟩,⟨39,52,17⟩,⟨39,69,30⟩,⟨56,0,56⟩,⟨56,56,13⟩,⟨69,56,43⟩][i]⟩,
     ⟨113,98,fun i => #v[⟨0,0,41⟩,⟨0,41,57⟩,⟨41,0,30⟩,⟨41,30,11⟩,⟨52,30,7⟩,⟨52,37,4⟩,⟨56,37,3⟩,⟨56,40,1⟩,⟨57,40,2⟩,⟨57,42,56⟩,⟨59,30,12⟩,⟨71,0,42⟩][i]⟩,
     ⟨118,103,fun i => #v[⟨0,0,43⟩,⟨0,43,60⟩,⟨43,0,30⟩,⟨43,30,13⟩,⟨56,30,9⟩,⟨56,39,4⟩,⟨60,39,6⟩,⟨60,45,58⟩,⟨65,30,8⟩,⟨65,38,1⟩,⟨66,38,7⟩,⟨73,0,45⟩][i]⟩,
     ⟨120,91,fun i => #v[⟨0,0,43⟩,⟨0,43,48⟩,⟨43,0,30⟩,⟨43,30,13⟩,⟨48,43,8⟩,⟨48,51,12⟩,⟨48,63,28⟩,⟨56,30,17⟩,⟨56,47,4⟩,⟨60,47,16⟩,⟨73,0,47⟩,⟨76,47,44⟩][i]⟩,
     ⟨120,101,fun i => #v[⟨0,0,32⟩,⟨0,32,28⟩,⟨0,60,41⟩,⟨28,32,4⟩,⟨28,36,24⟩,⟨32,0,36⟩,⟨41,60,11⟩,⟨41,71,30⟩,⟨52,36,16⟩,⟨52,52,19⟩,⟨68,0,52⟩,⟨71,52,49⟩][i]⟩,
     ⟨160,159,fun i => #v[⟨0,0,49⟩,⟨0,49,38⟩,⟨0,87,72⟩,⟨38,49,20⟩,⟨38,69,18⟩,⟨49,0,40⟩,⟨49,40,9⟩,⟨56,69,2⟩,⟨56,71,16⟩,⟨58,40,31⟩,⟨72,71,88⟩,⟨89,0,71⟩][i]⟩,
     ⟨162,142,fun i => #v[⟨0,0,57⟩,⟨0,57,85⟩,⟨57,0,40⟩,⟨57,40,17⟩,⟨74,40,10⟩,⟨74,50,7⟩,⟨81,50,3⟩,⟨81,53,4⟩,⟨84,40,13⟩,⟨85,53,12⟩,⟨85,65,77⟩,⟨97,0,65⟩][i]⟩,
     ⟨162,142,fun i => #v[⟨0,0,59⟩,⟨0,59,83⟩,⟨59,0,40⟩,⟨59,40,19⟩,⟨78,40,10⟩,⟨78,50,9⟩,⟨83,59,4⟩,⟨83,63,79⟩,⟨87,50,1⟩,⟨87,51,12⟩,⟨88,40,11⟩,⟨99,0,63⟩][i]⟩,
     ⟨162,157,fun i => #v[⟨0,0,41⟩,⟨0,41,36⟩,⟨0,77,80⟩,⟨36,41,5⟩,⟨36,46,31⟩,⟨41,0,46⟩,⟨67,46,20⟩,⟨67,66,11⟩,⟨78,66,9⟩,⟨78,75,2⟩,⟨80,75,82⟩,⟨87,0,75⟩][i]⟩,
     ⟨163,159,fun i => #v[⟨0,0,49⟩,⟨0,49,36⟩,⟨0,85,74⟩,⟨36,49,13⟩,⟨36,62,23⟩,⟨49,0,44⟩,⟨49,44,18⟩,⟨59,62,8⟩,⟨59,70,15⟩,⟨67,44,26⟩,⟨74,70,89⟩,⟨93,0,70⟩][i]⟩,
     ⟨165,157,fun i => #v[⟨0,0,44⟩,⟨0,44,36⟩,⟨0,80,77⟩,⟨36,44,8⟩,⟨36,52,28⟩,⟨44,0,52⟩,⟨64,52,15⟩,⟨64,67,13⟩,⟨77,67,2⟩,⟨77,69,88⟩,⟨79,52,17⟩,⟨96,0,69⟩][i]⟩,
     ⟨169,167,fun i => #v[⟨0,0,52⟩,⟨0,52,43⟩,⟨0,95,72⟩,⟨43,52,14⟩,⟨43,66,29⟩,⟨52,0,47⟩,⟨52,47,5⟩,⟨57,47,19⟩,⟨72,66,4⟩,⟨72,70,97⟩,⟨76,47,23⟩,⟨99,0,70⟩][i]⟩,
     ⟨177,145,fun i => #v[⟨0,0,56⟩,⟨0,56,89⟩,⟨56,0,30⟩,⟨56,30,26⟩,⟨82,30,4⟩,⟨82,34,15⟩,⟨82,49,7⟩,⟨86,0,34⟩,⟨89,49,8⟩,⟨89,57,88⟩,⟨97,34,23⟩,⟨120,0,57⟩][i]⟩,
     ⟨193,126,fun i => #v[⟨0,0,55⟩,⟨0,55,71⟩,⟨55,0,39⟩,⟨55,39,16⟩,⟨71,39,27⟩,⟨71,66,60⟩,⟨94,0,35⟩,⟨94,35,4⟩,⟨98,35,31⟩,⟨129,0,64⟩,⟨129,64,2⟩,⟨131,64,62⟩][i]⟩,
     ⟨193,129,fun i => #v[⟨0,0,57⟩,⟨0,57,72⟩,⟨57,0,42⟩,⟨57,42,15⟩,⟨72,42,35⟩,⟨72,77,52⟩,⟨99,0,34⟩,⟨99,34,8⟩,⟨107,34,26⟩,⟨107,60,17⟩,⟨124,60,69⟩,⟨133,0,60⟩][i]⟩,
     ⟨193,143,fun i => #v[⟨0,0,67⟩,⟨0,67,76⟩,⟨67,0,53⟩,⟨67,53,14⟩,⟨76,67,5⟩,⟨76,72,24⟩,⟨76,96,47⟩,⟨81,53,19⟩,⟨100,53,20⟩,⟨100,73,23⟩,⟨120,0,73⟩,⟨123,73,70⟩][i]⟩,
     ⟨297,263,fun i => #v[⟨0,0,109⟩,⟨0,109,154⟩,⟨109,0,68⟩,⟨109,68,41⟩,⟨150,68,27⟩,⟨150,95,14⟩,⟨154,109,11⟩,⟨154,120,143⟩,⟨164,95,13⟩,⟨164,108,1⟩,⟨165,108,12⟩,⟨177,0,120⟩][i]⟩,
     ⟨297,296,fun i => #v[⟨0,0,101⟩,⟨0,101,74⟩,⟨0,175,121⟩,⟨74,101,27⟩,⟨74,128,47⟩,⟨101,0,76⟩,⟨101,76,32⟩,⟨101,108,20⟩,⟨121,108,12⟩,⟨121,120,176⟩,⟨133,76,44⟩,⟨177,0,120⟩][i]⟩,
     ⟨303,257,fun i => #v[⟨0,0,103⟩,⟨0,103,154⟩,⟨103,0,52⟩,⟨103,52,51⟩,⟨154,52,1⟩,⟨154,53,14⟩,⟨154,67,41⟩,⟨154,108,149⟩,⟨155,0,40⟩,⟨155,40,13⟩,⟨168,40,27⟩,⟨195,0,108⟩][i]⟩,
     ⟨305,288,fun i => #v[⟨0,0,73⟩,⟨0,73,85⟩,⟨0,158,130⟩,⟨73,0,61⟩,⟨73,61,12⟩,⟨85,61,52⟩,⟨85,113,45⟩,⟨130,113,175⟩,⟨134,0,58⟩,⟨134,58,3⟩,⟨137,58,55⟩,⟨192,0,113⟩][i]⟩,
     ⟨305,303,fun i => #v[⟨0,0,68⟩,⟨0,68,100⟩,⟨0,168,135⟩,⟨68,0,43⟩,⟨68,43,25⟩,⟨93,43,18⟩,⟨93,61,7⟩,⟨100,61,72⟩,⟨100,133,35⟩,⟨111,0,61⟩,⟨135,133,170⟩,⟨172,0,133⟩][i]⟩,
     ⟨307,278,fun i => #v[⟨0,0,123⟩,⟨0,123,155⟩,⟨123,0,58⟩,⟨123,58,33⟩,⟨123,91,32⟩,⟨155,91,9⟩,⟨155,100,26⟩,⟨155,126,152⟩,⟨156,58,25⟩,⟨156,83,8⟩,⟨164,83,17⟩,⟨181,0,126⟩][i]⟩,
     ⟨308,285,fun i => #v[⟨0,0,66⟩,⟨0,66,76⟩,⟨0,142,143⟩,⟨66,0,47⟩,⟨66,47,19⟩,⟨76,66,9⟩,⟨76,75,67⟩,⟨85,47,28⟩,⟨113,0,75⟩,⟨143,75,45⟩,⟨143,120,165⟩,⟨188,0,120⟩][i]⟩,
     ⟨308,307,fun i => #v[⟨0,0,69⟩,⟨0,69,41⟩,⟨0,110,54⟩,⟨0,164,143⟩,⟨41,69,28⟩,⟨41,97,13⟩,⟨54,97,67⟩,⟨69,0,97⟩,⟨121,97,45⟩,⟨121,142,22⟩,⟨143,142,165⟩,⟨166,0,142⟩][i]⟩,
     ⟨313,247,fun i => #v[⟨0,0,83⟩,⟨0,83,164⟩,⟨83,0,42⟩,⟨83,42,41⟩,⟨124,42,1⟩,⟨124,43,40⟩,⟨125,0,43⟩,⟨164,43,4⟩,⟨164,47,51⟩,⟨164,98,149⟩,⟨168,0,47⟩,⟨215,0,98⟩][i]⟩,
     ⟨313,280,fun i => #v[⟨0,0,73⟩,⟨0,73,70⟩,⟨0,143,137⟩,⟨70,73,3⟩,⟨70,76,67⟩,⟨73,0,76⟩,⟨137,76,28⟩,⟨137,104,176⟩,⟨149,0,60⟩,⟨149,60,16⟩,⟨165,60,44⟩,⟨209,0,104⟩][i]⟩,
     ⟨313,295,fun i => #v[⟨0,0,88⟩,⟨0,88,59⟩,⟨0,147,148⟩,⟨59,88,22⟩,⟨59,110,37⟩,⟨81,88,7⟩,⟨81,95,15⟩,⟨88,0,95⟩,⟨96,95,52⟩,⟨148,95,35⟩,⟨148,130,165⟩,⟨183,0,130⟩][i]⟩,
     ⟨314,279,fun i => #v[⟨0,0,114⟩,⟨0,114,165⟩,⟨114,0,70⟩,⟨114,70,44⟩,⟨158,70,26⟩,⟨158,96,11⟩,⟨158,107,7⟩,⟨165,107,4⟩,⟨165,111,19⟩,⟨165,130,149⟩,⟨169,96,15⟩,⟨184,0,130⟩][i]⟩,
     ⟨315,278,fun i => #v[⟨0,0,118⟩,⟨0,118,160⟩,⟨118,0,74⟩,⟨118,74,44⟩,⟨160,118,5⟩,⟨160,123,155⟩,⟨162,74,30⟩,⟨162,104,11⟩,⟨162,115,3⟩,⟨165,115,8⟩,⟨173,104,19⟩,⟨192,0,123⟩][i]⟩,
     ⟨319,289,fun i => #v[⟨0,0,124⟩,⟨0,124,165⟩,⟨124,0,60⟩,⟨124,60,31⟩,⟨124,91,33⟩,⟨155,60,29⟩,⟨155,89,2⟩,⟨157,89,27⟩,⟨157,116,8⟩,⟨165,116,19⟩,⟨165,135,154⟩,⟨184,0,135⟩][i]⟩,
     ⟨321,272,fun i => #v[⟨0,0,106⟩,⟨0,106,166⟩,⟨106,0,51⟩,⟨106,51,55⟩,⟨157,0,47⟩,⟨157,47,4⟩,⟨161,47,43⟩,⟨161,90,16⟩,⟨166,106,11⟩,⟨166,117,155⟩,⟨177,90,27⟩,⟨204,0,117⟩][i]⟩,
     ⟨321,287,fun i => #v[⟨0,0,124⟩,⟨0,124,163⟩,⟨124,0,68⟩,⟨124,68,31⟩,⟨124,99,25⟩,⟨149,99,6⟩,⟨149,105,19⟩,⟨155,68,37⟩,⟨163,124,5⟩,⟨163,129,158⟩,⟨168,105,24⟩,⟨192,0,129⟩][i]⟩,
     ⟨323,262,fun i => #v[⟨0,0,91⟩,⟨0,91,171⟩,⟨91,0,54⟩,⟨91,54,37⟩,⟨128,54,17⟩,⟨128,71,20⟩,⟨145,0,68⟩,⟨145,68,3⟩,⟨148,68,23⟩,⟨171,68,42⟩,⟨171,110,152⟩,⟨213,0,110⟩][i]⟩,
     ⟨324,269,fun i => #v[⟨0,0,94⟩,⟨0,94,175⟩,⟨94,0,51⟩,⟨94,51,43⟩,⟨137,51,8⟩,⟨137,59,35⟩,⟨145,0,59⟩,⟨172,59,32⟩,⟨172,91,3⟩,⟨175,91,29⟩,⟨175,120,149⟩,⟨204,0,120⟩][i]⟩,
     ⟨326,267,fun i => #v[⟨0,0,101⟩,⟨0,101,166⟩,⟨101,0,58⟩,⟨101,58,43⟩,⟨144,58,15⟩,⟨144,73,28⟩,⟨159,0,60⟩,⟨159,60,13⟩,⟨166,101,6⟩,⟨166,107,160⟩,⟨172,60,47⟩,⟨219,0,107⟩][i]⟩,
     ⟨326,307,fun i => #v[⟨0,0,87⟩,⟨0,87,62⟩,⟨0,149,158⟩,⟨62,87,25⟩,⟨62,112,37⟩,⟨87,0,100⟩,⟨87,100,12⟩,⟨99,100,49⟩,⟨148,100,39⟩,⟨148,139,10⟩,⟨158,139,168⟩,⟨187,0,139⟩][i]⟩,
     ⟨329,279,fun i => #v[⟨0,0,113⟩,⟨0,113,166⟩,⟨113,0,57⟩,⟨113,57,56⟩,⟨166,113,3⟩,⟨166,116,163⟩,⟨169,57,15⟩,⟨169,72,44⟩,⟨170,0,43⟩,⟨170,43,14⟩,⟨184,43,29⟩,⟨213,0,116⟩][i]⟩,
     ⟨329,304,fun i => #v[⟨0,0,65⟩,⟨0,65,81⟩,⟨0,146,158⟩,⟨65,0,49⟩,⟨65,49,16⟩,⟨81,49,33⟩,⟨81,82,64⟩,⟨114,0,82⟩,⟨145,82,51⟩,⟨145,133,13⟩,⟨158,133,171⟩,⟨196,0,133⟩][i]⟩,
     ⟨334,299,fun i => #v[⟨0,0,129⟩,⟨0,129,170⟩,⟨129,0,70⟩,⟨129,70,34⟩,⟨129,104,25⟩,⟨154,104,9⟩,⟨154,113,16⟩,⟨163,70,36⟩,⟨163,106,7⟩,⟨170,106,29⟩,⟨170,135,164⟩,⟨199,0,135⟩][i]⟩,
     ⟨334,329,fun i => #v[⟨0,0,95⟩,⟨0,95,74⟩,⟨0,169,160⟩,⟨74,95,21⟩,⟨74,116,53⟩,⟨95,0,84⟩,⟨95,84,32⟩,⟨127,84,52⟩,⟨127,136,33⟩,⟨160,136,19⟩,⟨160,155,174⟩,⟨179,0,155⟩][i]⟩,
     ⟨335,303,fun i => #v[⟨0,0,71⟩,⟨0,71,72⟩,⟨0,143,160⟩,⟨71,0,70⟩,⟨71,70,1⟩,⟨72,70,73⟩,⟨141,0,66⟩,⟨141,66,4⟩,⟨145,66,62⟩,⟨145,128,15⟩,⟨160,128,175⟩,⟨207,0,128⟩][i]⟩,
     ⟨335,328,fun i => #v[⟨0,0,96⟩,⟨0,96,77⟩,⟨0,173,155⟩,⟨77,96,24⟩,⟨77,120,53⟩,⟨96,0,91⟩,⟨96,91,5⟩,⟨101,91,29⟩,⟨130,91,57⟩,⟨130,148,25⟩,⟨155,148,180⟩,⟨187,0,148⟩][i]⟩,
     ⟨336,257,fun i => #v[⟨0,0,114⟩,⟨0,114,143⟩,⟨114,0,85⟩,⟨114,85,29⟩,⟨143,85,56⟩,⟨143,141,43⟩,⟨143,184,73⟩,⟨186,141,13⟩,⟨186,154,30⟩,⟨199,0,137⟩,⟨199,137,17⟩,⟨216,137,120⟩][i]⟩,
     ⟨338,277,fun i => #v[⟨0,0,103⟩,⟨0,103,174⟩,⟨103,0,60⟩,⟨103,60,43⟩,⟨146,60,15⟩,⟨146,75,28⟩,⟨161,60,2⟩,⟨161,62,13⟩,⟨163,0,62⟩,⟨174,62,51⟩,⟨174,113,164⟩,⟨225,0,113⟩][i]⟩,
     ⟨338,295,fun i => #v[⟨0,0,65⟩,⟨0,65,62⟩,⟨0,127,168⟩,⟨62,65,3⟩,⟨62,68,59⟩,⟨65,0,68⟩,⟨121,68,12⟩,⟨121,80,47⟩,⟨133,0,80⟩,⟨168,80,45⟩,⟨168,125,170⟩,⟨213,0,125⟩][i]⟩,
     ⟨339,299,fun i => #v[⟨0,0,124⟩,⟨0,124,175⟩,⟨124,0,80⟩,⟨124,80,44⟩,⟨168,80,36⟩,⟨168,116,8⟩,⟨175,124,1⟩,⟨175,125,10⟩,⟨175,135,164⟩,⟨176,116,9⟩,⟨185,116,19⟩,⟨204,0,135⟩][i]⟩,
     ⟨344,289,fun i => #v[⟨0,0,109⟩,⟨0,109,180⟩,⟨109,0,61⟩,⟨109,61,48⟩,⟨157,61,25⟩,⟨157,86,23⟩,⟨170,0,49⟩,⟨170,49,12⟩,⟨180,86,39⟩,⟨180,125,164⟩,⟨182,49,37⟩,⟨219,0,125⟩][i]⟩,
     ⟨353,207,fun i => #v[⟨0,0,83⟩,⟨0,83,124⟩,⟨83,0,42⟩,⟨83,42,41⟩,⟨124,42,1⟩,⟨124,43,44⟩,⟨124,87,120⟩,⟨125,0,43⟩,⟨168,0,87⟩,⟨244,87,11⟩,⟨244,98,109⟩,⟨255,0,98⟩][i]⟩,
     ⟨353,232,fun i => #v[⟨0,0,81⟩,⟨0,81,58⟩,⟨0,139,93⟩,⟨58,81,23⟩,⟨58,104,35⟩,⟨81,0,104⟩,⟨93,104,128⟩,⟨185,0,68⟩,⟨185,68,36⟩,⟨221,68,32⟩,⟨221,100,132⟩,⟨253,0,100⟩][i]⟩,
     ⟨353,240,fun i => #v[⟨0,0,66⟩,⟨0,66,73⟩,⟨0,139,101⟩,⟨66,0,59⟩,⟨66,59,7⟩,⟨73,59,52⟩,⟨73,111,28⟩,⟨101,111,129⟩,⟨125,0,111⟩,⟨230,111,6⟩,⟨230,117,123⟩,⟨236,0,117⟩][i]⟩,
     ⟨353,255,fun i => #v[⟨0,0,92⟩,⟨0,92,59⟩,⟨0,151,104⟩,⟨59,92,33⟩,⟨59,125,26⟩,⟨85,125,7⟩,⟨85,132,19⟩,⟨92,0,132⟩,⟨104,132,123⟩,⟨224,0,129⟩,⟨224,129,3⟩,⟨227,129,126⟩][i]⟩,
     ⟨353,262,fun i => #v[⟨0,0,120⟩,⟨0,120,142⟩,⟨120,0,98⟩,⟨120,98,22⟩,⟨142,98,39⟩,⟨142,137,41⟩,⟨142,178,84⟩,⟨181,98,37⟩,⟨181,135,2⟩,⟨183,135,43⟩,⟨218,0,135⟩,⟨226,135,127⟩][i]⟩,
     ⟨353,280,fun i => #v[⟨0,0,93⟩,⟨0,93,70⟩,⟨0,163,117⟩,⟨70,93,23⟩,⟨70,116,47⟩,⟨93,0,116⟩,⟨117,116,64⟩,⟨117,180,100⟩,⟨181,116,28⟩,⟨181,144,36⟩,⟨209,0,144⟩,⟨217,144,136⟩][i]⟩,
     ⟨353,285,fun i => #v[⟨0,0,98⟩,⟨0,98,76⟩,⟨0,174,111⟩,⟨76,98,22⟩,⟨76,120,54⟩,⟨98,0,120⟩,⟨111,174,19⟩,⟨111,193,92⟩,⟨130,120,73⟩,⟨203,120,15⟩,⟨203,135,150⟩,⟨218,0,135⟩][i]⟩,
     ⟨368,225,fun i => #v[⟨0,0,104⟩,⟨0,104,121⟩,⟨104,0,61⟩,⟨104,61,26⟩,⟨104,87,17⟩,⟨121,87,9⟩,⟨121,96,129⟩,⟨130,61,35⟩,⟨165,0,96⟩,⟨250,96,11⟩,⟨250,107,118⟩,⟨261,0,107⟩][i]⟩,
     ⟨368,247,fun i => #v[⟨0,0,103⟩,⟨0,103,144⟩,⟨103,0,62⟩,⟨103,62,41⟩,⟨144,62,21⟩,⟨144,83,67⟩,⟨144,150,97⟩,⟨165,0,83⟩,⟨211,83,37⟩,⟨211,120,30⟩,⟨241,120,127⟩,⟨248,0,120⟩][i]⟩,
     ⟨368,265,fun i => #v[⟨0,0,126⟩,⟨0,126,139⟩,⟨126,0,113⟩,⟨126,113,13⟩,⟨139,113,59⟩,⟨139,172,93⟩,⟨198,113,25⟩,⟨198,138,34⟩,⟨223,113,16⟩,⟨223,129,9⟩,⟨232,129,136⟩,⟨239,0,129⟩][i]⟩,
     ⟨368,295,fun i => #v[⟨0,0,95⟩,⟨0,95,77⟩,⟨0,172,123⟩,⟨77,95,18⟩,⟨77,113,59⟩,⟨95,0,113⟩,⟨123,172,13⟩,⟨123,185,110⟩,⟨136,113,72⟩,⟨208,0,160⟩,⟨208,160,25⟩,⟨233,160,135⟩][i]⟩,
     ⟨377,231,fun i => #v[⟨0,0,95⟩,⟨0,95,136⟩,⟨95,0,61⟩,⟨95,61,34⟩,⟨129,61,27⟩,⟨129,88,7⟩,⟨136,88,20⟩,⟨136,108,123⟩,⟨156,0,108⟩,⟨259,108,5⟩,⟨259,113,118⟩,⟨264,0,113⟩][i]⟩,
     ⟨377,256,fun i => #v[⟨0,0,115⟩,⟨0,115,141⟩,⟨115,0,61⟩,⟨115,61,54⟩,⟨141,115,28⟩,⟨141,143,113⟩,⟨169,61,7⟩,⟨169,68,75⟩,⟨176,0,68⟩,⟨244,0,133⟩,⟨244,133,10⟩,⟨254,133,123⟩][i]⟩,
     ⟨386,207,fun i => #v[⟨0,0,94⟩,⟨0,94,113⟩,⟨94,0,75⟩,⟨94,75,19⟩,⟨113,75,56⟩,⟨113,131,76⟩,⟨169,0,111⟩,⟨169,111,20⟩,⟨189,111,96⟩,⟨280,0,106⟩,⟨280,106,5⟩,⟨285,106,101⟩][i]⟩,
     ⟨386,247,fun i => #v[⟨0,0,109⟩,⟨0,109,138⟩,⟨109,0,80⟩,⟨109,80,29⟩,⟨138,80,51⟩,⟨138,131,116⟩,⟨189,0,82⟩,⟨189,82,49⟩,⟨238,82,33⟩,⟨238,115,16⟩,⟨254,115,132⟩,⟨271,0,115⟩][i]⟩,
     ⟨386,277,fun i => #v[⟨0,0,129⟩,⟨0,129,148⟩,⟨129,0,110⟩,⟨129,110,19⟩,⟨148,110,59⟩,⟨148,169,108⟩,⟨207,110,32⟩,⟨207,142,27⟩,⟨234,142,5⟩,⟨234,147,22⟩,⟨239,0,147⟩,⟨256,147,130⟩][i]⟩][i]

set_option synthInstance.maxSize 2048 in
theorem correct : ∀ i, (examples i).Good := by
  unfold Good Certificate DistinctSizes GridBoxes CheckAt
  decide +kernel

theorem apart : distinguish examples := by decide +kernel

theorem part0 : Report examples candidates (slice candidates 0 13) 14 7 := by
  unfold Report
  decide +kernel

theorem part13 : Report examples candidates (slice candidates 13 13) 10 5 := by
  unfold Report
  decide +kernel

theorem part26 : Report examples candidates (slice candidates 26 13) 16 8 := by
  unfold Report
  decide +kernel

theorem part39 : Report examples candidates (slice candidates 39 13) 16 8 := by
  unfold Report
  decide +kernel

theorem part52 : Report examples candidates (slice candidates 52 13) 24 12 := by
  unfold Report
  decide +kernel

theorem part65 : Report examples candidates (slice candidates 65 13) 18 9 := by
  unfold Report
  decide +kernel

theorem part78 : Report examples candidates (slice candidates 78 13) 18 9 := by
  unfold Report
  decide +kernel

theorem part91 : Report examples candidates (slice candidates 91 13) 12 6 := by
  unfold Report
  decide +kernel

theorem part104 : Report examples candidates (slice candidates 104 13) 12 6 := by
  unfold Report
  decide +kernel

theorem part117 : Report examples candidates (slice candidates 117 13) 20 10 := by
  unfold Report
  decide +kernel

theorem part130 : Report examples candidates (slice candidates 130 13) 16 8 := by
  unfold Report
  decide +kernel

theorem part143 : Report examples candidates (slice candidates 143 13) 14 7 := by
  unfold Report
  decide +kernel

theorem part156 : Report examples candidates (slice candidates 156 13) 14 7 := by
  unfold Report
  decide +kernel

theorem part169 : Report examples candidates (slice candidates 169 13) 18 9 := by
  unfold Report
  decide +kernel

theorem part182 : Report examples candidates (slice candidates 182 13) 24 12 := by
  unfold Report
  decide +kernel

theorem part195 : Report examples candidates (slice candidates 195 13) 22 11 := by
  unfold Report
  decide +kernel

theorem part208 : Report examples candidates (slice candidates 208 13) 4 2 := by
  unfold Report
  decide +kernel

theorem part221 : Report examples candidates (slice candidates 221 13) 0 0 := by
  unfold Report
  decide +kernel

theorem part234 : Report examples candidates (slice candidates 234 13) 0 0 := by
  unfold Report
  decide +kernel

theorem part247 : Report examples candidates (slice candidates 247 13) 0 0 := by
  unfold Report
  decide +kernel

theorem part260 : Report examples candidates (slice candidates 260 13) 0 0 := by
  unfold Report
  decide +kernel

theorem part273 : Report examples candidates (slice candidates 273 13) 0 0 := by
  unfold Report
  decide +kernel

theorem part286 : Report examples candidates (slice candidates 286 13) 0 0 := by
  unfold Report
  decide +kernel

theorem part299 : Report examples candidates (slice candidates 299 13) 0 0 := by
  unfold Report
  decide +kernel

theorem part312 : Report examples candidates (slice candidates 312 13) 0 0 := by
  unfold Report
  decide +kernel

theorem part325 : Report examples candidates (slice candidates 325 13) 0 0 := by
  unfold Report
  decide +kernel

theorem part338 : Report examples candidates (slice candidates 338 13) 0 0 := by
  unfold Report
  decide +kernel

theorem part351 : Report examples candidates (slice candidates 351 13) 20 10 := by
  unfold Report
  decide +kernel

theorem part364 : Report examples candidates (slice candidates 364 13) 16 8 := by
  unfold Report
  decide +kernel

theorem part377 : Report examples candidates (slice candidates 377 13) 12 6 := by
  unfold Report
  decide +kernel

theorem part390 : Report examples candidates (slice candidates 390 13) 12 6 := by
  unfold Report
  decide +kernel

theorem part403 : Report examples candidates (slice candidates 403 13) 16 8 := by
  unfold Report
  decide +kernel

theorem part416 : Report examples candidates (slice candidates 416 13) 16 8 := by
  unfold Report
  decide +kernel

theorem part429 : Report examples candidates (slice candidates 429 13) 8 4 := by
  unfold Report
  decide +kernel

theorem part442 : Report examples candidates (slice candidates 442 13) 18 9 := by
  unfold Report
  decide +kernel

theorem part455 : Report examples candidates (slice candidates 455 13) 20 10 := by
  unfold Report
  decide +kernel

theorem part468 : Report examples candidates (slice candidates 468 13) 22 11 := by
  unfold Report
  decide +kernel

theorem part481 : Report examples candidates (slice candidates 481 13) 12 6 := by
  unfold Report
  decide +kernel

theorem part494 : Report examples candidates (slice candidates 494 13) 20 10 := by
  unfold Report
  decide +kernel

theorem part507 : Report examples candidates (slice candidates 507 13) 22 11 := by
  unfold Report
  decide +kernel

theorem part520 : Report examples candidates (slice candidates 520 13) 22 11 := by
  unfold Report
  decide +kernel

theorem part533 : Report examples candidates (slice candidates 533 13) 14 7 := by
  unfold Report
  decide +kernel

theorem part546 : Report examples candidates (slice candidates 546 13) 14 7 := by
  unfold Report
  decide +kernel

theorem part559 : Report examples candidates (slice candidates 559 13) 0 0 := by
  unfold Report
  decide +kernel

theorem part572 : Report examples candidates (slice candidates 572 13) 0 0 := by
  unfold Report
  decide +kernel

theorem part585 : Report examples candidates (slice candidates 585 1) 0 0 := by
  unfold Report
  decide +kernel

theorem joined : Report examples candidates candidates 536 268 := by
  apply from_start
  apply stitch (u := 522) (v := 261) part0
  apply stitch (u := 512) (v := 256) part13
  apply stitch (u := 496) (v := 248) part26
  apply stitch (u := 480) (v := 240) part39
  apply stitch (u := 456) (v := 228) part52
  apply stitch (u := 438) (v := 219) part65
  apply stitch (u := 420) (v := 210) part78
  apply stitch (u := 408) (v := 204) part91
  apply stitch (u := 396) (v := 198) part104
  apply stitch (u := 376) (v := 188) part117
  apply stitch (u := 360) (v := 180) part130
  apply stitch (u := 346) (v := 173) part143
  apply stitch (u := 332) (v := 166) part156
  apply stitch (u := 314) (v := 157) part169
  apply stitch (u := 290) (v := 145) part182
  apply stitch (u := 268) (v := 134) part195
  apply stitch (u := 264) (v := 132) part208
  apply stitch (u := 264) (v := 132) part221
  apply stitch (u := 264) (v := 132) part234
  apply stitch (u := 264) (v := 132) part247
  apply stitch (u := 264) (v := 132) part260
  apply stitch (u := 264) (v := 132) part273
  apply stitch (u := 264) (v := 132) part286
  apply stitch (u := 264) (v := 132) part299
  apply stitch (u := 264) (v := 132) part312
  apply stitch (u := 264) (v := 132) part325
  apply stitch (u := 264) (v := 132) part338
  apply stitch (u := 244) (v := 122) part351
  apply stitch (u := 228) (v := 114) part364
  apply stitch (u := 216) (v := 108) part377
  apply stitch (u := 204) (v := 102) part390
  apply stitch (u := 188) (v := 94) part403
  apply stitch (u := 172) (v := 86) part416
  apply stitch (u := 164) (v := 82) part429
  apply stitch (u := 146) (v := 73) part442
  apply stitch (u := 126) (v := 63) part455
  apply stitch (u := 104) (v := 52) part468
  apply stitch (u := 92) (v := 46) part481
  apply stitch (u := 72) (v := 36) part494
  apply stitch (u := 50) (v := 25) part507
  apply stitch (u := 28) (v := 14) part520
  apply stitch (u := 14) (v := 7) part533
  apply stitch (u := 0) (v := 0) part546
  apply stitch (u := 0) (v := 0) part559
  apply stitch (u := 0) (v := 0) part572
  apply stitch (u := 0) (v := 0) part585
  exact finish (by decide +kernel)

theorem table_size : candidates.length = 586 := by decide +kernel

theorem vertical {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect) (k : R.order = 12)
    (t : ∀ i, (R.tile i).side < R.width) : ∃ b ∈ candidates, ∃ d, R.Projection b d := by
  obtain ⟨b,l,d,h⟩ := Squared.project_two (keep := kept) p k t
    (fun i lo hi => found i lo (by omega))
  exact ⟨b,List.contains_iff_mem.mp l,d,h⟩

theorem count : Squared.Count 12 67 (fun R => R.Perfect ∧ R.Simple) := by
  apply classify correct (by decide) apart joined.1
  intro R p s
  exact vertical p (by simp [Squared.order]) (Squared.side_lt_of_simple s (by simp [Squared.order]))

theorem not_square {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect)
    (k : R.order = 12) : ¬ R.IsSquare := by
  intro f
  obtain ⟨b,t,d,h⟩ := vertical p k (Squared.side_lt_of_square f)
  have m : b.width ≠ b.height := (by decide +kernel : ∀ v ∈ candidates, v.width ≠ v.height) _ t
  have w : d * b.width = d * b.height := h.wide.symm.trans (f.trans h.high)
  exact m (by exact_mod_cast mul_left_cancel₀ h.positive.ne' w)

end Twelve

end Xu.Tiling
