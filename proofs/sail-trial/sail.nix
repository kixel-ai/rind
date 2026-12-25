# The Sail that prints `sail/`: rems-project/sail at the commit of its PR 1772, which keeps local
# variables that a tuple assignment updates. No release has it yet. Needs nothing of lean-sail.
let
  lock = builtins.fromJSON (builtins.readFile ../../flake.lock);
  nixpkgs = lock.nodes.${lock.nodes.quest.inputs.nixpkgs}.locked;
  pkgs = import (fetchTarball {
    url = "https://github.com/${nixpkgs.owner}/${nixpkgs.repo}/archive/${nixpkgs.rev}.tar.gz";
    sha256 = nixpkgs.narHash;
  }) { };
  rev = "f7a1fedbce8b762935e60e6b45c0f28b89656344";
  sail = pkgs.ocamlPackages.sail.overrideAttrs {
    version = rev;
    patches = [ ];
    doCheck = false;
    src = pkgs.fetchFromGitHub {
      owner = "rems-project";
      repo = "sail";
      inherit rev;
      hash = "sha256-BS966D6ByuAaJEodr1R8hiuoYm0m0NCFr5/qD8AD1uY=";
    };
  };
in
pkgs.writeShellScriptBin "sail" ''
  PATH=${pkgs.z3}/bin:$PATH exec ${sail}/bin/sail "$@"
''
